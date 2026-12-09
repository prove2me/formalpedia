-- Prove2me | Theorems.hex_c4.hex_e6.Thm_CanonicalStiefelLieSync_polyEval_neg
-- name    : CanonicalStiefelLieSync.polyEval_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:15:05.215579+00:00
-- url     : https://prove2.me/theorems/c4e6bcd3-726d-58c4-884b-acc4059f80e0
-- title:
--   Poly Eval neg (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.polyEval_neg` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L246-L248

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.polyEval_neg (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyNeg p) x0 x1 x2 x3 = -(polyEval p x0 x1 x2 x3) := by sorry
