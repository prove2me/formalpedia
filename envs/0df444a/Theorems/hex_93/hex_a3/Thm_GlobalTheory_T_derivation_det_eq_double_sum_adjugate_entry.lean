-- Prove2me | Theorems.hex_93.hex_a3.Thm_GlobalTheory_T_derivation_det_eq_double_sum_adjugate_entry
-- name    : GlobalTheory.T.derivation_det_eq_double_sum_adjugate_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:25:52.514714+00:00
-- url     : https://prove2.me/theorems/93a3889e-f3dd-4375-8d30-85c5fca81cd2
-- title:
--   T: derivation det eq double sum adjugate entry
-- statement:
--   The T construction uses the derivation det eq double sum adjugate entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDetEqDoubleSumAdjugateEntryStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDetEqDoubleSumAdjugateEntryStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntry
import Mathlib
import Definitions.hex_f4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derivation_det_eq_double_sum_adjugate_entry : ∀ {K R : Type} [CommRing K] [CommRing R] [Algebra K R] (δ : Derivation K R R) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R), δ M.det = ∑ i, ∑ j, M.adjugate j i * δ (M i j) := by sorry
