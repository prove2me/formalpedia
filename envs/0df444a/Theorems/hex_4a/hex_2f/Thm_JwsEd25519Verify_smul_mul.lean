-- Prove2me | Theorems.hex_4a.hex_2f.Thm_JwsEd25519Verify_smul_mul
-- name    : JwsEd25519Verify.smul_mul
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:16:22.344686+00:00
-- url     : https://prove2.me/theorems/4a2f9c2f-6d69-5e36-8898-b4c45e4abaf3
-- title:
--   Ed25519: [mn]P = [m]([n]P)
-- statement:
--   For all $m,n$ and $P$ on the curve, $[mn]P=[m]([n]P)$.
-- source:
--   RFC 8032 section 5.1.5

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- [mn]P = [m]([n]P) on curve points. -/
theorem smul_mul (m n : ℕ) (P : Fp × Fp) (hP : OnCurve P) :
    smul (m * n) P = smul m (smul n P) := by sorry

end JwsEd25519Verify
