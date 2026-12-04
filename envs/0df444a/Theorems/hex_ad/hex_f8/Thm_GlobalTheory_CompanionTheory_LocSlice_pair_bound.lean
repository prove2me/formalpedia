-- Prove2me | Theorems.hex_ad.hex_f8.Thm_GlobalTheory_CompanionTheory_LocSlice_pair_bound
-- name    : GlobalTheory.CompanionTheory.LocSlice.pair_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:24:13.306974+00:00
-- url     : https://prove2.me/theorems/adf85803-582c-54de-8781-d025ba722299
-- title:
--   Loc Slice: pair bound
-- statement:
--   The Loc Slice construction uses the pair bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L72-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L72-L116

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_d0.hex_0e.Thm_Formalism_LogVandermondeBounds_StandardLattice_pair_bound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice

theorem GlobalTheory.CompanionTheory.LocSlice.pair_bound {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalGroup X] [IsTopologicalGroup Y] [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] (μ₁ : Measure X) (μ₂ : Measure Y)
    [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] (m : MeasurableSpace (X × Y)) (e : Prod.instMeasurableSpace = m)
    (Γ : Subgroup (X × Y)) [Countable Γ] (μ : @Measure (X × Y) m)
    (hL : @Measure.IsMulLeftInvariant _ m _ μ) (hO : @Measure.IsOpenPosMeasure _ _ m μ)
    (hLF : @IsLocallyFiniteMeasure _ m _ μ) (Fd : Set (X × Y))
    (hF : @IsFundamentalDomain Γ (X × Y) _ _ m Fd μ) (f : X × Y → ℂ) (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (w : X × Y → ℝ) (K : ℕ) (hw1 : ∀ x, 1 ≤ w x) :
    ∃ c : NNReal, ∀ (A : Set X) (B : Set Y) (W : ℝ) (N : ℕ), IsCompact A → IsCompact B →
      (∀ γ ∈ Γ, ∀ p ∈ A ×ˢ B, w (γ * p) ≤ W) →
      (∀ x, {γ : Γ | (γ : X × Y) * x ∈ A ×ˢ B}.encard ≤ N) →
      (∫⁻ x in A, ∫⁻ y in B, ‖f (x, y)‖ₑ ^ 2 ∂μ₂ ∂μ₁ ≤ c * (N * (ENNReal.ofReal (W ^ (2 * K)) *
        @lintegral _ m (@Measure.restrict _ m μ Fd)
          fun x => ENNReal.ofReal (w x ^ (-(2 * K : ℤ))) * ‖f x‖ₑ ^ 2))) ∧
      (∫⁻ y in B, ∫⁻ x in A, ‖f (x, y)‖ₑ ^ 2 ∂μ₁ ∂μ₂ ≤ c * (N * (ENNReal.ofReal (W ^ (2 * K)) *
        @lintegral _ m (@Measure.restrict _ m μ Fd)
          fun x => ENNReal.ofReal (w x ^ (-(2 * K : ℤ))) * ‖f x‖ₑ ^ 2))) := by sorry
