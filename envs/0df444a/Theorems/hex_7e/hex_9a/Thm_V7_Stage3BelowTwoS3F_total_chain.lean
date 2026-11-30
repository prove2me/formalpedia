-- Prove2me | Theorems.hex_7e.hex_9a.Thm_V7_Stage3BelowTwoS3F_total_chain
-- name    : V7.Stage3BelowTwoS3F.total_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:22:46.145101+00:00
-- url     : https://prove2.me/theorems/7e9a63ba-7819-4848-a8ef-f8c6dca195b7
-- title:
--   Stage3 Below Two S3 F: total chain
-- statement:
--   The Stage3 Below Two S3 F construction uses the total chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L193-L202
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L193-L202

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.total_chain (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m₁ m₂ : ℕ) (hm₁ : m₁ = horizon p eps M D) :
    chainChecks (phaseOneObs p eps M D x0 oracle 0)
      (phaseOneNewTrace p eps M D x0 oracle m₁ ++
        phaseTwoNewTrace p eps M D x0 oracle m₂) =
      allChecks p eps M D x0 oracle m₁ m₂ := by sorry
