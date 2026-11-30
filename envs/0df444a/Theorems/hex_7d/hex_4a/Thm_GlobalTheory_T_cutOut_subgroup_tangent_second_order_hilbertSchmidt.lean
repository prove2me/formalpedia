-- Prove2me | Theorems.hex_7d.hex_4a.Thm_GlobalTheory_T_cutOut_subgroup_tangent_second_order_hilbertSchmidt
-- name    : GlobalTheory.T.cutOut_subgroup_tangent_second_order_hilbertSchmidt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:12:34.31223+00:00
-- url     : https://prove2.me/theorems/7d4afe21-efbb-5625-b2f5-2f2d8d5fcb7d
-- title:
--   T: cut Out subgroup tangent second order hilbert Schmidt
-- statement:
--   The T construction uses the cut Out subgroup tangent second order hilbert Schmidt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement.lean#L6-L7

import Mathlib
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidt
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_05.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cutOut_subgroup_tangent_second_order_hilbertSchmidt : ∀ (n : ℕ) (ε : Fin n → Bool) (S : Set (Formalism.REAL.UJ ε)) (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), IsCut ε S E → ∀ g ∈ S, nrm (uMat g - 1 - cmb E (crd E (uMat g - 1))) ≤ nrm (uMat g - 1) ^ 2 := by sorry
