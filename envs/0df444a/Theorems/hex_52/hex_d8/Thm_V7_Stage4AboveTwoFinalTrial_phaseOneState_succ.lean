-- Prove2me | Theorems.hex_52.hex_d8.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneState_succ
-- name    : V7.Stage4AboveTwoFinalTrial.phaseOneState_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:57:28.316124+00:00
-- url     : https://prove2.me/theorems/52d8b83a-e10f-511a-b9bf-7510dff3d01b
-- title:
--   Stage4 Above Two Final Trial: phase One State succ
-- statement:
--   The Stage4 Above Two Final Trial construction uses the phase One State succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Semantics.lean#L46-L63
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Semantics.lean#L46-L63

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage4AboveTwoFinalTrial.semanticsPropDecidable

theorem V7.Stage4AboveTwoFinalTrial.phaseOneState_succ (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    phaseOneState p eps M D x0 oracle (k + 1) =
      let state := phaseOneState p eps M D x0 oracle k
      let sNext := state.s - increment p (etaF p) (nF p eps M D) k •
        normalizedGradient M D (phaseOneObs p eps M D x0 oracle k)
      let vNext := aboveMirrorMap p sNext
      let xNext :=
        (weight p (etaF p) (nF p eps M D) k /
          weight p (etaF p) (nF p eps M D) (k + 1)) • state.x +
        (increment p (etaF p) (nF p eps M D) (k + 1) /
          weight p (etaF p) (nF p eps M D) (k + 1)) • vNext +
        (increment p (etaF p) (nF p eps M D) k /
          weight p (etaF p) (nF p eps M D) (k + 1)) • (vNext - state.v)
      ⟨sNext, vNext, xNext⟩ := by sorry
