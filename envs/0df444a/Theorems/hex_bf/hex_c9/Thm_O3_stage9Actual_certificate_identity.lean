-- Prove2me | Theorems.hex_bf.hex_c9.Thm_O3_stage9Actual_certificate_identity
-- name    : O3.stage9Actual_certificate_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:56.044607+00:00
-- url     : https://prove2.me/theorems/bfc91085-d1d5-543e-8884-646086def434
-- title:
--   O3: stage9 Actual certificate identity
-- statement:
--   The exact source identity instantiated by the actual oracle data and the
--   actual recursive OGM-G execution.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L112-L149
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L112-L149

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9Actual_certificate_identity
    (n : ℕ) (hn : 1 ≤ n) (oracle : PairOracle d) (M : ℝ) (U : Vec d)
    (fstar : ℝ) (hM : M ≠ 0) :
    let cfg := stage9ExecutionConfig n oracle M U
    ogmgFunctionValue cfg 0 - fstar -
        (stage9Theta n 0) ^ 2 / (2 * M) * ogmgGradientSq cfg n =
      Stage9Certificate.ogmgCertificateRhs n (stage9Kappa n)
        (stage9ActualPsi cfg fstar) (ogmgPairTerm cfg) := by sorry
