-- Prove2me | Theorems.hex_8a.hex_dd.Thm_CanonicalStiefelLieSync_natCmp_eq_iff
-- name    : CanonicalStiefelLieSync.natCmp_eq_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:12:47.650463+00:00
-- url     : https://prove2.me/theorems/8add6dfa-3922-52d0-b98b-8d9696a02cd2
-- title:
--   Nat Cmp eq iff: Soundness proofs of Poly4 normalizer (using only Int arithmetic & propext)
-- statement:
--   Soundness proofs of Poly4 normalizer (using only Int arithmetic & propext)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CanonicalStiefelLieSync.natCmp_eq_iff` from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L167-L171

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.natCmp_eq_iff : ∀ a b : Nat, natCmp a b = .eq → a = b := by sorry
