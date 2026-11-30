-- Prove2me | Theorems.hex_bb.hex_0d.Thm_GlobalTheory_T_hs_le_weighted_sum_blockVariances_of_gap
-- name    : GlobalTheory.T.hs_le_weighted_sum_blockVariances_of_gap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:39:51.863139+00:00
-- url     : https://prove2.me/theorems/bb0d7cb1-a4fb-519e-a1dc-31256d795d18
-- title:
--   T: hs le weighted sum block Variances of gap
-- statement:
--   The T construction uses the hs le weighted sum block Variances of gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsLeWeightedSumBlockVariancesOfGapStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsLeWeightedSumBlockVariancesOfGapStatement.lean#L6-L7

import Mathlib
import Definitions.hex_25.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsLeWeightedSumBlockVariancesOfGap
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_90.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsLeWeightedSumBlockVariancesOfGapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hs_le_weighted_sum_blockVariances_of_gap : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ), StrictAnti lam → GapAtLeast ε lam h → inP ε Y → h * hs Y / 2 ≤ ∑ i : Fin (n - 1), (lam ⟨i.val, by omega⟩ - lam ⟨i.val + 1, by omega⟩ + 1) * ∑ a : Fin n, ∑ b : Fin n, if i.val + 1 ≤ a.val ∧ b.val < i.val + 1 then ‖Y a b‖ ^ 2 else 0 := by sorry
