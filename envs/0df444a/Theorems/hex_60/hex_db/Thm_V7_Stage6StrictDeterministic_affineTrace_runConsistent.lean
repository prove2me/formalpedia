-- Prove2me | Theorems.hex_60.hex_db.Thm_V7_Stage6StrictDeterministic_affineTrace_runConsistent
-- name    : V7.Stage6StrictDeterministic.affineTrace_runConsistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:30:50.416798+00:00
-- url     : https://prove2.me/theorems/60db572a-16c0-4da1-b41b-d94bfb0d8a59
-- title:
--   Stage6 Strict Deterministic: affine Trace run Consistent
-- statement:
--   The Stage6 Strict Deterministic construction uses the affine Trace run Consistent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/AffineTrace.lean#L91-L101
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/AffineTrace.lean#L91-L101

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.affineTrace_runConsistent (method : StrictLocalMethod) (eps : ℝ) (n : ℕ) :
    StrictRunConsistent method (strictAffineOracle eps method.x0)
      (affineTrace method eps n) := by sorry
