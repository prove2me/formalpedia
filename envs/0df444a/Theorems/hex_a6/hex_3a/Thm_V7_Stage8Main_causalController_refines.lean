-- Prove2me | Theorems.hex_a6.hex_3a.Thm_V7_Stage8Main_causalController_refines
-- name    : V7.Stage8Main.causalController_refines
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:42.124473+00:00
-- url     : https://prove2.me/theorems/a63a93d3-57ab-53f9-82db-06fbdb1578a6
-- title:
--   Stage8 Main: causal Controller refines
-- statement:
--   The Stage8 Main construction uses the causal Controller refines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L223-L283
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/Refinement.lean#L223-L283

import Definitions.hex_0c.hex_a2.Def_V7_Proofs_Stage8Main_Controller
import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.causalController_refines (data : RuntimeData d)
    (inst : PositiveInstance data.input.p d data.input.x0)
    (hcached : data.cached.observation = inst.oracle.observe data.input.x0)
    (hlarge : data.input.eps < lpNorm (conjugateExponent data.input.p)
      (inst.oracle.gradient data.input.x0))
    (publicPrefix : List (Observation d)) :
    ∀ {controllerFuel : ℕ} {state : RuntimeControllerState d}
      {finish : RuntimeFinish d},
      runController data inst hcached hlarge controllerFuel state = .success finish →
      ∃ methodFuel,
        (currentMethod d).runFuel inst.oracle methodFuel (.controllerReady data state)
          (publicPrefix ++ reportsTrace state.reports) =
        some (⟨finish.returned,
          publicPrefix ++ reportsTrace finish.reports⟩ : O3.RunResult d) := by sorry
