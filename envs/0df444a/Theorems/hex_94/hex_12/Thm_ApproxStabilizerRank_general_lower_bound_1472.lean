-- Prove2me | Theorems.hex_94.hex_12.Thm_ApproxStabilizerRank_general_lower_bound_1472
-- name    : ApproxStabilizerRank.general_lower_bound_1472
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-16T02:59:35.97977+00:00
-- url     : https://prove2.me/theorems/9412d430-d1c9-5a84-b8a4-abe983d310c3
-- title:
--   An unconditional exponential lower bound for approximate stabilizer rank via four-qubit filters
-- statement:
--   Write $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2}$. For every $n\geq 0$ and every $0\leq\delta<1$, every complex vector $\psi$ satisfying $\|\psi-|T\rangle^{\otimes n}\|_2\leq\delta$ has exact stabilizer rank
--
--   $$
--   \chi(\psi)\geq (1-\delta^2)\,2^{n/1472}.
--   $$
--
--   Thus the same bound holds for the minimum rank over this entire closed ball. There is no constraint on the stabilizers, the coefficients, or the norm of $\psi$.
-- source:
--   An independently proved weaker exponent for the Proposition 37 milestone https://prove2.me/theorems/b2dadbb8-c708-556a-97d6-a8bce0dc3ef1. The argument adapts the Bell triangle and error subtraction approach of the research draft sharp_rank.tex §9. It uses a separate four-qubit projection, sparse binary labels and the verified arithmetic tensor geometry bounds, avoiding the scored exterior power estimate. The proof uses the Clifford averaging and Bell triangle results on Prove2Me.

import Definitions.hex_93.hex_34.Def_StabilizerRank
open StabilizerRank
open scoped BigOperators

theorem ApproxStabilizerRank.general_lower_bound_1472 (n : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1) :
    ∀ ψ : QState n,
      (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2 →
      (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 1472) ≤ (stabRank ψ : ℝ) := by sorry
