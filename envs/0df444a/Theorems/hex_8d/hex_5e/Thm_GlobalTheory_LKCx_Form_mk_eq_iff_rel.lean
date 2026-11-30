-- Prove2me | Theorems.hex_8d.hex_5e.Thm_GlobalTheory_LKCx_Form_mk_eq_iff_rel
-- name    : GlobalTheory.LKCx.Form.mk_eq_iff_rel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:08.471983+00:00
-- url     : https://prove2.me/theorems/8d5e243a-de6a-54c5-b9f4-233190ae1494
-- title:
--   Form: mk eq iff rel
-- statement:
--   The Form construction uses the mk eq iff rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotMkEqIffPositiveScalarFormIsomorphic.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotMkEqIffPositiveScalarFormIsomorphic.lean#L27-L31

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_cf.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotMkEqIffPositiveScalarFormIsomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.Form

theorem GlobalTheory.LKCx.Form.mk_eq_iff_rel : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P Q : Form G),
    Quot.mk Form.Rel P = Quot.mk Form.Rel Q ↔ Form.Rel P Q := by sorry
