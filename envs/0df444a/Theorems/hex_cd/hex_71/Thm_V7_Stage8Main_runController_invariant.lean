-- Prove2me | Theorems.hex_cd.hex_71.Thm_V7_Stage8Main_runController_invariant
-- name    : V7.Stage8Main.runController_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:54.703596+00:00
-- url     : https://prove2.me/theorems/cd719bd3-27a2-543d-98c1-6e35b10120c6
-- title:
--   Stage8 Main: run Controller invariant
-- statement:
--   The Stage8 Main construction uses the run Controller invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/History.lean#L188-L226
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/History.lean#L188-L226

import Definitions.hex_2c.hex_f2.Def_V7_Proofs_Stage8Main_AnchorSplice
import Definitions.hex_81.hex_3d.Def_V7_Proofs_Stage2Resume_Amortization
import Definitions.hex_2d.hex_7b.Def_V7_Proofs_Stage8Main_History
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.runController_invariant (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0)) :
    ∀ {fuel state finish},
      ReadyInvariant data inst state →
      runController data inst hcached hlarge fuel state = .success finish →
      FinishInvariant data inst finish := by sorry
