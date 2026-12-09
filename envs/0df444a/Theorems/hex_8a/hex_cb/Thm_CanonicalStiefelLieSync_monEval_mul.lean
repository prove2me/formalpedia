-- Prove2me | Theorems.hex_8a.hex_cb.Thm_CanonicalStiefelLieSync_monEval_mul
-- name    : CanonicalStiefelLieSync.monEval_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:13:20.649845+00:00
-- url     : https://prove2.me/theorems/8acbf3d0-f31a-5942-92a9-71e2c27004f6
-- title:
--   Mon Eval mul (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.monEval_mul` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L250-L260

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.monEval_mul (a b : Mon4) (x0 x1 x2 x3 : Int) :
    monEval (monMul a b) x0 x1 x2 x3 = monEval a x0 x1 x2 x3 * monEval b x0 x1 x2 x3 := by sorry
