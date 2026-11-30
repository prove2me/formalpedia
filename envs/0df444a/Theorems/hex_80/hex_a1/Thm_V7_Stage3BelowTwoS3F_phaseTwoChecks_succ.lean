-- Prove2me | Theorems.hex_80.hex_a1.Thm_V7_Stage3BelowTwoS3F_phaseTwoChecks_succ
-- name    : V7.Stage3BelowTwoS3F.phaseTwoChecks_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:38:07.00981+00:00
-- url     : https://prove2.me/theorems/80a13a38-de17-425d-a9d7-f71c4c8e0867
-- title:
--   Stage3 Below Two S3 F: phase Two Checks succ
-- statement:
--   The Stage3 Below Two S3 F construction uses the phase Two Checks succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L30-L36
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L30-L36

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable

theorem V7.Stage3BelowTwoS3F.phaseTwoChecks_succ (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    phaseTwoChecks p eps M D x0 oracle (k + 1) =
      phaseTwoChecks p eps M D x0 oracle k ++
        [cocoCheck (phaseTwoObs p eps M D x0 oracle k)
          (phaseTwoObs p eps M D x0 oracle (k + 1))] := by sorry
