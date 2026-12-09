-- Prove2me | Theorems.hex_bd.hex_bf.Thm_CanonicalStiefelLieSync_quaternion_noncommutativity_cancellation
-- name    : CanonicalStiefelLieSync.quaternion_noncommutativity_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:13:54.119122+00:00
-- url     : https://prove2.me/theorems/bdbf0f54-4078-57a7-ab28-e13c23594a7b
-- title:
--   Quaternion noncommutativity cancellation: Theorem 6 (Quaternion Non-Commutativity Cancellation Mechanism — ZERO AXIOMS!):
-- statement:
--   Theorem 6 (Quaternion Non-Commutativity Cancellation Mechanism — ZERO AXIOMS!):
--       For EVERY quaternion `u = (w, x, y, z) in H`:
--         (i) `sum_{e in {1,i,j,k}} e * u * conj(e) = (4w, 0, 0, 0)` (annihilates `Im(u)` identically!)
--         (ii) `sum_{e in {1,i,j,k}} conj(e) * u * conj(e) = (-2w, 2x, 2y, 2z) = -2 * conj(u)`.
--       This algebraic cancellation is the exact reason `||Im tr M||^2` vanishes identically on
--       `St_H(r, d)` and `Sp(d)` while obstructing `St_C(r, d)` at `lam = 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CanonicalStiefelLieSync.quaternion_noncommutativity_cancellation` from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L414-L435

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.quaternion_noncommutativity_cancellation (w x y z : Int) :
    let u : ZQ := ⟨w, x, y, z⟩
    let s1 := ZQ.add (ZQ.add (ZQ.mul (ZQ.mul q1 u) (ZQ.conj q1))
                             (ZQ.mul (ZQ.mul qi u) (ZQ.conj qi)))
                     (ZQ.add (ZQ.mul (ZQ.mul qj u) (ZQ.conj qj))
                             (ZQ.mul (ZQ.mul qk u) (ZQ.conj qk)))
    let s2 := ZQ.add (ZQ.add (ZQ.mul (ZQ.mul (ZQ.conj q1) u) (ZQ.conj q1))
                             (ZQ.mul (ZQ.mul (ZQ.conj qi) u) (ZQ.conj qi)))
                     (ZQ.add (ZQ.mul (ZQ.mul (ZQ.conj qj) u) (ZQ.conj qj))
                             (ZQ.mul (ZQ.mul (ZQ.conj qk) u) (ZQ.conj qk)))
    s1 = ⟨4 * w, 0, 0, 0⟩ ∧ s2 = ZQ.scale (-2) (ZQ.conj u) := by sorry
