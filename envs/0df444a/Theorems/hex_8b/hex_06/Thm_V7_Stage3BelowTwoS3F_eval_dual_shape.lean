-- Prove2me | Theorems.hex_8b.hex_06.Thm_V7_Stage3BelowTwoS3F_eval_dual_shape
-- name    : V7.Stage3BelowTwoS3F.eval_dual_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:58:18.133098+00:00
-- url     : https://prove2.me/theorems/8b06a6e8-74fc-48b3-bd19-3398e2028037
-- title:
--   Stage3 Below Two S3 F: eval dual shape
-- statement:
--   The Stage3 Below Two S3 F construction uses the eval dual shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L87-L199
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L87-L199

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable

theorem V7.Stage3BelowTwoS3F.eval_dual_shape (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k fuel : ℕ) (G : VectorSeq d)
    (horizonEq : k + fuel = horizon p eps M D)
    (hP : ∀ j < horizon p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 oracle j)
      (phaseOneObs p eps M D x0 oracle (j + 1)))
    (hQ : ∀ j < k, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 oracle j)
      (phaseTwoObs p eps M D x0 oracle (j + 1)))
    (hG : ∀ i ≤ k, G i =
      (phaseTwoOracle p eps M D x0 oracle).gradient
        (dualQ p (horizon p eps M D)
          (phaseTwoOracle p eps M D x0 oracle) i))
    (hlarge : eps < lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 oracle k).gradient) :
    let n := horizon p eps M D
    let oracle₂ := phaseTwoOracle p eps M D x0 oracle
    ∃ m₁ m₂, FullShape p eps M D x0 oracle
      (Program.eval oracle fuel
        (dualProgram p eps M D n k (phaseTwoCenter p eps M D x0 oracle)
          (dualQ p n oracle₂ k) (dualR p n oracle₂ k) G
          (phaseTwoObs p eps M D x0 oracle k)
          (allChecks p eps M D x0 oracle n k) fuel)
        (phaseOneNewTrace p eps M D x0 oracle n ++
          phaseTwoNewTrace p eps M D x0 oracle k)) m₁ m₂ := by sorry
