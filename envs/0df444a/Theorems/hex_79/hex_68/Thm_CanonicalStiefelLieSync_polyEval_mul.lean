-- Prove2me | Theorems.hex_79.hex_68.Thm_CanonicalStiefelLieSync_polyEval_mul
-- name    : CanonicalStiefelLieSync.polyEval_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:15:25.320765+00:00
-- url     : https://prove2.me/theorems/7968626e-52d2-5e7e-9a5f-a98f0f3fd1af
-- title:
--   Poly Eval mul (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.polyEval_mul` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L276-L282

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.polyEval_mul (p q : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyMul p q) x0 x1 x2 x3 = polyEval p x0 x1 x2 x3 * polyEval q x0 x1 x2 x3 := by sorry
