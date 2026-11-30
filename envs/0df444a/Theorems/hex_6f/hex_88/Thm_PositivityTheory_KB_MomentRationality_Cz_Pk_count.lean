-- Prove2me | Theorems.hex_6f.hex_88.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_count
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:50.013003+00:00
-- url     : https://prove2.me/theorems/6f88dd6d-fc65-5dc1-8068-75cf55683791
-- title:
--   Pk: count
-- statement:
--   The Pk construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/UmatUpper.lean#L84-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/UmatUpper.lean#L84-L156

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.count (s0 : Fin N → ℝ) : ∃ F : Finset (SpecialLinearGroup (Fin N) GaussianInt),
    (∀ c ∈ F, ((c : Matrix (Fin N) (Fin N) GaussianInt).map GaussianInt.toComplex).BlockTriangular id ∧
      ∀ i j, i ≤ j → ‖(((c : Matrix (Fin N) (Fin N) GaussianInt) i j : GaussianInt) : ℂ)‖ ≤
        2 * Real.exp (s0 i - s0 j)) ∧
    ENNReal.ofReal (Real.exp (2 * Phi s0)) ≤ F.card := by sorry
