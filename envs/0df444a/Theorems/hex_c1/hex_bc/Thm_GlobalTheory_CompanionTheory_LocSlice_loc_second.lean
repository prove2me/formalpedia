-- Prove2me | Theorems.hex_c1.hex_bc.Thm_GlobalTheory_CompanionTheory_LocSlice_loc_second
-- name    : GlobalTheory.CompanionTheory.LocSlice.loc_second
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:16.076122+00:00
-- url     : https://prove2.me/theorems/c1bc1909-7009-539c-bbef-bf6ac57260c6
-- title:
--   Loc Slice: loc second
-- statement:
--   The Loc Slice construction uses the loc second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L241-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L241-L271

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.LocSlice.loc_second (hT : SizeT) (hM : MultC) (hI : InterpolationL2Bound) (D : Dom E a b) (K : ℕ) (F : H E a b → ℂ)
    (hF : Continuous F) (hinv : LeftInv (fun _ : Unit => F)) (hW : WL2 D K (fun _ : Unit => F))
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun y x => F (x, y)))) (x₀ : GA E a)
    (μ : Measure (GA E b)) (hμ : μ.IsHaarMeasure) :
    ∃ (C : ℝ) (M : ℕ), ∀ S : Set (GA E b), IsCompact S → ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
      Mult S n → (∀ g ∈ S, logSize g ≤ R) →
      ∫⁻ g in S, ‖F (x₀, g)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C * n * (1 + R) ^ M) := by sorry
