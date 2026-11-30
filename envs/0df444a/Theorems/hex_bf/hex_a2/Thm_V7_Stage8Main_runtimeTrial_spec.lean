-- Prove2me | Theorems.hex_bf.hex_a2.Thm_V7_Stage8Main_runtimeTrial_spec
-- name    : V7.Stage8Main.runtimeTrial_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:38:51.586489+00:00
-- url     : https://prove2.me/theorems/bfa2c182-41e3-5c9f-bc1d-948a80e83a8a
-- title:
--   Stage8 Main: runtime Trial spec
-- statement:
--   The Stage8 Main construction uses the runtime Trial spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalSpec.lean#L136-L221
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalSpec.lean#L136-L221

import Definitions.hex_cd.hex_5c.Def_V7_Proofs_Stage8Main_RuntimeMachine
import Definitions.hex_79.hex_17.Def_V7_Proofs_Stage8Main_LocalSpec
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.runtimeTrial_spec (data : RuntimeData d)
    (state : RuntimeControllerState d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0)) :
    Nonempty (LocalRunSpec data state inst) := by sorry
