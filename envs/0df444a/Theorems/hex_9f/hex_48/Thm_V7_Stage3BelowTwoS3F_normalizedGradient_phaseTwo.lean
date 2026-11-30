-- Prove2me | Theorems.hex_9f.hex_48.Thm_V7_Stage3BelowTwoS3F_normalizedGradient_phaseTwo
-- name    : V7.Stage3BelowTwoS3F.normalizedGradient_phaseTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:39:11.754016+00:00
-- url     : https://prove2.me/theorems/9f484a06-9a31-420a-9a2a-5190922450c2
-- title:
--   Stage3 Below Two S3 F: normalized Gradient phase Two
-- statement:
--   The Stage3 Below Two S3 F construction uses the normalized Gradient phase Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L71-L77
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L71-L77

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable

theorem V7.Stage3BelowTwoS3F.normalizedGradient_phaseTwo (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    normalizedGradient M D (phaseTwoObs p eps M D x0 oracle k) =
      (phaseTwoOracle p eps M D x0 oracle).gradient
        (dualQ p (horizon p eps M D)
          (phaseTwoOracle p eps M D x0 oracle) k) := by sorry
