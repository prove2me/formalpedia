-- Prove2me | Theorems.hex_be.hex_16.Thm_V7_Stage4AboveTwoFinalTrial_eval_dual_shape
-- name    : V7.Stage4AboveTwoFinalTrial.eval_dual_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:59.975601+00:00
-- url     : https://prove2.me/theorems/be1638e5-0f9f-58ea-9bd9-6ebfc081ee67
-- title:
--   Stage4 Above Two Final Trial: eval dual shape
-- statement:
--   The Stage4 Above Two Final Trial construction uses the eval dual shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Semantics.lean#L86-L185
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Semantics.lean#L86-L185

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage4AboveTwoFinalTrial.semanticsPropDecidable

theorem V7.Stage4AboveTwoFinalTrial.eval_dual_shape (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k fuel : ℕ) (G : VectorSeq d)
    (horizonEq : k + fuel = nD p eps M D)
    (hP : ∀ j < nF p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 oracle j)
      (phaseOneObs p eps M D x0 oracle (j + 1)))
    (hQ : ∀ j < k, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 oracle j)
      (phaseTwoObs p eps M D x0 oracle (j + 1)))
    (hG : ∀ i ≤ k, G i =
      (phaseTwoOracle p eps M D x0 oracle).gradient
        (dualQ p (etaD p eps M D) (nD p eps M D)
          (phaseTwoOracle p eps M D x0 oracle) i))
    (hlarge : eps < lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 oracle k).gradient) :
    ∃ m₁ m₂, FullShape p eps M D x0 oracle
      (Program.eval oracle fuel
        (dualProgram p eps M D (etaD p eps M D) (nD p eps M D) k
          (phaseTwoCenter p eps M D x0 oracle)
          (dualQ p (etaD p eps M D) (nD p eps M D)
            (phaseTwoOracle p eps M D x0 oracle) k)
          (dualR p (etaD p eps M D) (nD p eps M D)
            (phaseTwoOracle p eps M D x0 oracle) k)
          G (phaseTwoObs p eps M D x0 oracle k)
          (allChecks p eps M D x0 oracle (nF p eps M D) k) fuel)
        (phaseOneNewTrace p eps M D x0 oracle (nF p eps M D) ++
          phaseTwoNewTrace p eps M D x0 oracle k)) m₁ m₂ := by sorry
