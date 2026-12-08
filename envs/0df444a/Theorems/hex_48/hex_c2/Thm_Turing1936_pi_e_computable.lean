-- Prove2me | Theorems.hex_48.hex_c2.Thm_Turing1936_pi_e_computable
-- name    : Turing1936.pi_e_computable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:35.343395+00:00
-- url     : https://prove2.me/theorems/48c23afd-372f-590e-a028-e5c917852e79
-- title:
--   π and e (§10) — π and e are computable numbers
-- statement:
--   $\pi$ and $e$ are computable numbers.
--
--   Differences from the source:
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, π and e are computable (§10), p. 256

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.pi_e_computable`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- π and e are computable (§10, p. 256). -/
theorem pi_e_computable :
    ComputableNumber Real.pi ∧ ComputableNumber (Real.exp 1) := by sorry

end Turing1936
