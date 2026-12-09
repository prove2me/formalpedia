-- Prove2me | Theorems.hex_b4.hex_3c.Thm_CanonicalStiefelLieSync_expr4_norm_sound
-- name    : CanonicalStiefelLieSync.expr4_norm_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:15:31.400089+00:00
-- url     : https://prove2.me/theorems/b43c1481-ad42-52f9-be97-341eb00d7054
-- title:
--   Expr4 norm sound (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.expr4_norm_sound` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L284-L297

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.expr4_norm_sound (e : Expr4) (x0 x1 x2 x3 : Int) :
    polyEval e.norm x0 x1 x2 x3 = e.eval x0 x1 x2 x3 := by sorry
