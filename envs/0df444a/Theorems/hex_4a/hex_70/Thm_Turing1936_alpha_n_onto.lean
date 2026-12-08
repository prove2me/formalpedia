-- Prove2me | Theorems.hex_4a.hex_70.Thm_Turing1936_alpha_n_onto
-- name    : Turing1936.alpha_n_onto
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:58.556063+00:00
-- url     : https://prove2.me/theorems/4a70a443-dd8d-5761-a904-14692e2efad9
-- title:
--   αₙ runs through the computable numbers (§10) — {αₙ : n satisfactory} is the set of computable numbers
-- statement:
--   As $n$ runs through the satisfactory numbers, $\alpha_n=\tan(\pi(\beta_n-\tfrac12))$ ($\alpha_n=0$ if $\beta_n\in\{0,1\}$), $\beta_n$ the number computed by $M(n)$, runs through exactly the computable numbers.
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, α_n runs through the computable numbers (§10), p. 255

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.alpha_n_onto`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- `αₙ` runs through the computable numbers (§10, pp. 254–255): as `n` runs through the
satisfactory numbers, `αₙ = tan(π(βₙ − ½))` (`αₙ = 0` if `βₙ ∈ {0, 1}`) runs through exactly the
computable numbers. -/
theorem alpha_n_onto :
    {x : ℝ | ∃ n : ℕ, Satisfactory n ∧ alphaN n = x} = {x : ℝ | ComputableNumber x} := by sorry

end Turing1936
