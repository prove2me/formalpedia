-- Prove2me | Theorems.hex_5f.hex_ae.Thm_JwsEd25519Verify_smul_onCurve
-- name    : JwsEd25519Verify.smul_onCurve
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:15:27.302356+00:00
-- url     : https://prove2.me/theorems/5faec003-bfd9-5e5c-a6dd-8f0553ba5edd
-- title:
--   Ed25519: multiples of a point are on the curve
-- statement:
--   For every $n\in\mathbb N$ and every point $P$ of $-x^2+y^2=1+dx^2y^2$ over $\mathbb F_p$ ($p=2^{255}-19$), `smul n P`, the $n$-fold sum $P+(P+\dots+(P+(0,1)))$, lies on the curve. Follows from `add_onCurve` and `zero_onCurve` of `JwsEd25519Curve`.
-- source:
--   RFC 8032 section 5.1.5 (scalar multiplication)

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- Every multiple of a curve point is a curve point. -/
theorem smul_onCurve (n : ℕ) (P : Fp × Fp) (hP : OnCurve P) :
    OnCurve (smul n P) := by sorry

end JwsEd25519Verify
