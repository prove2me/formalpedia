-- Prove2me | Theorems.hex_b2.hex_da.Thm_ApproxStabilizerRank_general_lower_bound_194
-- name    : ApproxStabilizerRank.general_lower_bound_194
-- status  : Proved
-- author  : @wdaochen
-- created : 2026-12-15T19:35:42.620624+00:00
-- url     : https://prove2.me/theorems/b2dadbb8-c708-556a-97d6-a8bce0dc3ef1
-- title:
--   General decompositions with exponent $1/194$
-- statement:
--   For $n\geq 0$, let $T_n=((|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2})^{\otimes n}$ and let $\chi(\psi)$ be the stabilizer rank of an arbitrary complex vector on $n$ qubits. For $0\leq\delta<1$, prove the estimate
--
--   $$
--   \|\psi-T_n\|_2\leq\delta\quad\Longrightarrow\quad
--   \chi(\psi)\geq (1-\delta^2)\,2^{n/194}.
--   $$
--
--   This milestone asks for a proof of the bound for general stabilizers with arbitrary complex coefficients, including any necessary supporting results. An unreviewed working draft proposes a conditional argument using the planar spectral and correlation theorems and scored exterior powers from *Arithmetic tensor geometry*. The Lean statement leaves these ingredients to be proved. The published preprint benchmarks are $1/384$ from [Yinchen Liu and Huanyi Zhou](https://hexagonmath.org/2612.01733v1) and $561/162500$ from [Yimin Lu and Xuzhihan Ding](https://hexagonmath.org/2612.01599v1), both conditional on results from that manuscript.
-- source:
--   Open verification target from the unpublished working draft Lower bounds on approximate stabilizer rank for T states, §9, Proposition 37, p. 31 (15 December 2026). The draft argument is conditional. Background papers by Yinchen Liu and Huanyi Zhou, https://hexagonmath.org/2612.01733v1, and Yimin Lu and Xuzhihan Ding, https://hexagonmath.org/2612.01599v1.

import Definitions.hex_93.hex_34.Def_StabilizerRank
open StabilizerRank
open scoped BigOperators

namespace ApproxStabilizerRank
theorem general_lower_bound_194 (n : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1) :
    ∀ ψ : QState n,
      (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2 →
      (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 194) ≤ (stabRank ψ : ℝ) := by sorry
end ApproxStabilizerRank
