-- Prove2me | Theorems.hex_93.hex_dd.Thm_Sublemma_MO_mo_359065
-- name    : Sublemma.MO.mo_359065
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:50.701359+00:00
-- url     : https://prove2.me/theorems/93dd89ca-176e-5d23-a436-864b0a6b721f
-- title:
--   Sublemma.MO.mo_359065
-- statement:
--   MathOverflow 359065, as1, “Convergence of the expectation of a random variable
--   when conditioned on its sum with another, independent but not identically distributed”
--   (https://mathoverflow.net/q/359065). We state the proposed asymptotic estimate,
--   not a Gaussian approximation. Write `m n = n * s n` for the nonnegative integer
--   observed total. By independence, conditional on the total `t`, the mass at
--   `X = k` is proportional to its binomial mass times the Poisson mass at `t-k`.
--   Cancelling the common positive factor `exp (-λ) * q^n / t!` gives `weight` below,
--   where `λ = n*(q+ε)`. The conditional expectation is used only on positive-mass
--   events (automatically the case eventually since `q > 0` and `ε → 0`). Dieter
--   Kadelka pointed out in the comments that zero perturbations would imply eventual
--   exact equality, and gave a numerical discrepancy; one finite n alone does not
--   settle that asymptotic assertion.
-- source:
--   https://mathoverflow.net/questions/359065

import Mathlib
import Definitions.hex_ce.hex_1c.Def_Sublemma_Rem_mo_359065

set_option autoImplicit false

open Problem
open Filter
open scoped Topology BigOperators

namespace Sublemma.MO
theorem mo_359065 : ∀ (q : ℝ), 0 < q → q < 1 → ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ),
    (∀ n, 0 ≤ q + ε n) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |mean n (m n) q (ε n) / n - (1-q)| ≤
        C * (|(m n : ℝ)/n - 1| + |ε n|) := by sorry
end Sublemma.MO
