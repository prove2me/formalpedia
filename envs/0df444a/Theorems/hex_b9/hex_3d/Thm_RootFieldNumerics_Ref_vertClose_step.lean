-- Prove2me | Theorems.hex_b9.hex_3d.Thm_RootFieldNumerics_Ref_vertClose_step
-- name    : RootFieldNumerics.Ref.vertClose_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:11:25.703363+00:00
-- url     : https://prove2.me/theorems/b93d4cfe-344a-5ce8-9eb8-122cae91d573
-- title:
--   Ref: vert Close step
-- statement:
--   The Ref construction uses the vert Close step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/VertCloseStep.lean#L18-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/VertCloseStep.lean#L18-L98

import Mathlib
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
import Definitions.hex_3c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_SamePotTransRsmul
import Definitions.hex_5b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonTwo
import Definitions.hex_69.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonThreeStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b2.hex_87.Def_Development_WeilBound_CoreStatements_FlagImmersions_VertCloseStep
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)

theorem RootFieldNumerics.Ref.vertClose_step {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) {d : ℕ} (hA : IsArithVar (mCoordIdeal y) d) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    {q m N : ℕ} (hq : 0 < q) (hm : 0 < m) (hmT : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ T) {β : Type} (I : Finset β)
    (hI : I.card ≤ N) (f g : β → MRing ι) (df dg : β → K → ℕ) (u : β → Ω) (A₁ B₁ : β → HermLine ι) (A B : HermLine ι)
    (hf : ∀ r, IsMultiHomog (f r) (df r)) (hg : ∀ r, IsMultiHomog (g r) (dg r)) (hfP : ∀ r, f r ∉ mCoordIdeal y)
    (hgP : ∀ r, g r ∉ mCoordIdeal y) (hu0 : ∀ r, u r ≠ 0) (hu : ∀ r, aeval y (f r) = u r * aeval y (g r))
    (hd : ∀ r k, (df r k : ℤ) - dg r k = (A₁ r).a k - (B₁ r).a k)
    (hiso : ∀ r, ∀ z ∈ mcPts (mCoordIdeal y), ‖eval z (map (Int.castRingHom ℂ) (f r))‖ * (B₁ r).h z =
      ‖eval z (map (Int.castRingHom ℂ) (g r))‖ * (A₁ r).h z)
    (hval : ∀ r, ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∀ W : ValuationSubring Ω,
      (∀ p, y p / y ⟨p.1, c p.1⟩ ∈ W) →
      (m : Ω) * (u r * ∏ k, y ⟨k, c k⟩ ^ (-((df r k : ℤ) - dg r k))) ^ q ∈ W ∧
      (m : Ω) * ((u r * ∏ k, y ⟨k, c k⟩ ^ (-((df r k : ℤ) - dg r k)))⁻¹) ^ q ∈ W)
    (hAa : A.a = -∑ r ∈ I, (A₁ r).a) (hBa : B.a = -∑ r ∈ I, (B₁ r).a)
    (hAh : ∀ z ∈ mcPts (mCoordIdeal y), Real.log (A.h z) = -∑ r ∈ I, Real.log ((A₁ r).h z))
    (hBh : ∀ z ∈ mcPts (mCoordIdeal y), Real.log (B.h z) = -∑ r ∈ I, Real.log ((B₁ r).h z)) :
    PB.VertClose (mCoordIdeal y) T (fun p => (padicValNat p (m ^ N) : ℝ) / q) A B := by sorry
