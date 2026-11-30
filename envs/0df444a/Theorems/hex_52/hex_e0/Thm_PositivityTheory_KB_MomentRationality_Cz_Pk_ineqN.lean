-- Prove2me | Theorems.hex_52.hex_e0.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_ineqN
-- name    : PositivityTheory.KB.MomentRationality.Cz.Pk.ineqN
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:59:18.8169+00:00
-- url     : https://prove2.me/theorems/52e074fa-649c-59c9-b79e-e937a911830f
-- title:
--   Pk: ineq N
-- statement:
--   The Pk construction uses the ineq N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L107-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/AbsLeA.lean#L107-L142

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

theorem PositivityTheory.KB.MomentRationality.Cz.Pk.ineqN (n : ℕ) (hn : 1 ≤ n) (T B : ℝ) (hB : B < 2 * n) : ∃ c ε : ℝ, 0 < ε ∧ ∀ t : ℕ → ℝ,
    (∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + T) → ∑ k ∈ range (n + 1), t k = 0 →
    B * ∑ k ∈ range n, |t k - t (k + 1)| - 2 * ∑ j ∈ range (n + 1), ∑ i ∈ range j, (t i - t j) ≤
      c - ε * ∑ k ∈ range (n + 1), |t k| := by sorry
