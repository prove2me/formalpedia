-- Prove2me | Theorems.hex_d1.hex_3d.Thm_Turing1936_algebraic_computable
-- name    : Turing1936.algebraic_computable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:04.102309+00:00
-- url     : https://prove2.me/theorems/d13ddc32-a1db-588e-bf5b-985b5d310fb3
-- title:
--   Algebraic numbers (§10 and introduction) — real algebraic numbers and real parts of algebraic numbers are computable
-- statement:
--   Every real algebraic number is computable (§10, p. 257), and the real part of every (complex) algebraic number is computable (introduction, p. 230).
--
--   Differences from the source:
--   - encoding: algebraic number → IsAlgebraic ℚ (a root of a non-zero rational polynomial), for x : ℝ and for z : ℂ; reason: the usual definition
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, Real algebraic numbers are computable (§10), p. 257

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.algebraic_computable`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Real algebraic numbers are computable (§10, p. 257), and (introduction, p. 230) the real part
of every algebraic number is computable. -/
theorem algebraic_computable :
    (∀ x : ℝ, IsAlgebraic ℚ x → ComputableNumber x) ∧
    (∀ z : ℂ, IsAlgebraic ℚ z → ComputableNumber z.re) := by sorry

end Turing1936
