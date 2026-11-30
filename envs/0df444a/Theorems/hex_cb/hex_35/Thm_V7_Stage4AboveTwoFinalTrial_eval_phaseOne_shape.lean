-- Prove2me | Theorems.hex_cb.hex_35.Thm_V7_Stage4AboveTwoFinalTrial_eval_phaseOne_shape
-- name    : V7.Stage4AboveTwoFinalTrial.eval_phaseOne_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:48:56.471422+00:00
-- url     : https://prove2.me/theorems/cb3552de-1274-4dfd-8478-db951a6b08be
-- title:
--   Stage4 Above Two Final Trial: eval phase One shape
-- statement:
--   The Stage4 Above Two Final Trial construction uses the eval phase One shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Semantics.lean#L187-L276
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Semantics.lean#L187-L276

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage4AboveTwoFinalTrial.semanticsPropDecidable

theorem V7.Stage4AboveTwoFinalTrial.eval_phaseOne_shape (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k fuel : ℕ)
    (horizonEq : k + fuel = nF p eps M D)
    (hP : ∀ j < k, cocoPairHolds p M
      (phaseOneObs p eps M D x0 oracle j)
      (phaseOneObs p eps M D x0 oracle (j + 1)))
    (hlarge : eps < lpNorm (conjugateExponent p)
      (phaseOneObs p eps M D x0 oracle k).gradient) :
    ∃ m₁ m₂, FullShape p eps M D x0 oracle
      (Program.eval oracle (phaseOneBudget (nD p eps M D) fuel)
        (phaseOneProgram p eps M D (etaF p) (etaD p eps M D) x0
          (nF p eps M D) (nD p eps M D) k
          (phaseOneState p eps M D x0 oracle k)
          (phaseOneObs p eps M D x0 oracle k)
          (phaseOneChecks p eps M D x0 oracle k) fuel)
        (phaseOneNewTrace p eps M D x0 oracle k)) m₁ m₂ := by sorry
