-- Prove2me | Theorems.hex_6c.hex_12.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_column_off_index
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_column_off_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:00:36.193456+00:00
-- url     : https://prove2.me/theorems/6c121612-40f2-486a-a168-b35a85059893
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: signed Lp Symmetry column off index
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the signed Lp Symmetry column off index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L147-L161
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/SymmetryClassification.lean#L147-L161

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_column_off_index {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    {i : Fin d} {k : Fin d}
    (hk : k ≠ signedLpColumnIndex hp Q Qdual hsym i) :
    Q (coordinateUnit i) k = 0 := by sorry
