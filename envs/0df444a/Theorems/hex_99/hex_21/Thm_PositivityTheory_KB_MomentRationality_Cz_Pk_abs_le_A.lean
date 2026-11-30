-- Prove2me | Theorems.hex_99.hex_21.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_abs_le_A
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.abs_le_A
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:59:11.566848+00:00
-- url     : https://prove2.me/theorems/9921b125-a33d-5adb-a0fe-39a7c793ce89
-- title:
--   Pk: abs le A
-- statement:
--   The Pk construction uses the abs le A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L65-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L65-L105

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_44.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_AbsLeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.abs_le_A (t : ℕ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (h : ∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ)
    (hs : ∑ k ∈ range (n + 1), t k = 0) {i : ℕ} (hi : i ≤ n) : |t i| ≤ (t 0 - t n) + 2 * n * τ := by sorry
