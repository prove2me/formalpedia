-- Prove2me | Theorems.hex_da.hex_a0.Thm_CarbonPricingTraffic_section_7_affine_minimal_price_on_piece
-- name    : CarbonPricingTraffic.section_7_affine_minimal_price_on_piece
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:02:03.896007+00:00
-- url     : https://prove2.me/theorems/daa0fbd9-e380-511e-b26d-8ff0e33bcbb5
-- title:
--   Non-separable affine travel times: the minimal budget-implementing price is an explicit root on one piece of the equilibrium curve
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the minimal carbon price that meets an emission budget is the root of an affine equation on a single piece of the equilibrium curve. This is the terminal step of the binary search in the proof of Theorem 5.2, carried over from separable piecewise-affine costs to the non-separable affine setting.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z\in\mathbb R^{P}$. It need not be symmetric. Let $g\in\mathbb R^P$ be constant externality factors, and write $G(x)=\sum_p g_p x_p$ for the total externality. For each price $\lambda$ let $x(\lambda)$ be the unique Wardrop equilibrium of the priced costs $\tau_p(x)+\lambda g_p$.
--
--   There are breakpoints $0=t_0<t_1<\dots<t_n$ with $n\le 2\cdot 2^{|P|}$ such that $x$ is affine on every interval $[t_{k-1},t_k]$ and on $[t_n,\infty)$. Moreover, let $B$ be a budget with $G(x(\lambda))\le B$ for some $\lambda\ge0$. Then the minimal such price $\lambda^*=\min\{\lambda\ge0: G(x(\lambda))\le B\}$ exists, and one of the following holds.
--
--   1. $\lambda^*=0$.
--   2. For some $k\in\{1,\dots,n\}$ we have $t_{k-1}<\lambda^*\le t_k$, $G(x(t_{k-1}))>B\ge G(x(t_k))$, and
--   $$\lambda^*=t_{k-1}+\frac{\bigl(G(x(t_{k-1}))-B\bigr)\,(t_k-t_{k-1})}{G(x(t_{k-1}))-G(x(t_k))}.$$
--   3. $t_n<\lambda^*$, $G(x(t_n))>B$, and
--   $$\lambda^*=t_n+\frac{G(x(t_n))-B}{G(x(t_n))-G(x(t_n+1))}.$$
--
--   Once the piece containing $\lambda^*$ is known, the exact minimal price follows from linear interpolation of the emissions at two prices. A search over the at most $2\cdot2^{|P|}$ pieces therefore determines $\lambda^*$ exactly.
--
--   **Formalization Note.** Minimality is stated over all prices $\lambda\ge0$. The breakpoint vector and the piecewise affinity use the platform predicate `AffineOnSet` from `Def_CarbonPricingTraffic_PiecewiseAffine`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: proof of Theorem 5.2 (pp. 32-33, terminal step of the binary search); Lemma 4.1 (p. 25); Section 7 (p. 40), extending the algorithms beyond separable piecewise-affine travel times.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the minimal budget-implementing price
is an explicit root on one piece of the equilibrium curve** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, pp. 32–33: "If
G(x(λ̲)) > B and G(x(λ̄)) ≤ B, there is a unique λ ∈ (λ̲, λ̄] such that G(x(λ)) = B and this value can
be computed explicitly and yields the solution to the problem", there for separable piecewise-affine
travel times; Lemma 4.1, p. 25; Section 7, p. 40, extending the algorithms beyond separable
piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix
`A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric), constant externality factors
`g`, and `G(x) = ∑_p g_p x_p`. Then the unique-equilibrium curve `x(λ)` has breakpoints
`0 = t_0 < … < t_n`, `n ≤ 2 · 2^|P|`, with `x` affine on each `[t_{k-1}, t_k]` and on `[t_n, ∞)`, and
for every budget `B` met at some price `λ ≥ 0` the minimal such price `λ*` exists and either
1. `λ* = 0`, or
2. `t_{k-1} < λ* ≤ t_k` for some `k`, with `G(x(t_{k-1})) > B ≥ G(x(t_k))` and
   `λ* = t_{k-1} + (G(x(t_{k-1})) − B)(t_k − t_{k-1}) / (G(x(t_{k-1})) − G(x(t_k)))`, or
3. `t_n < λ*`, with `G(x(t_n)) > B` and `λ* = t_n + (G(x(t_n)) − B) / (G(x(t_n)) − G(x(t_n + 1)))`. -/
theorem section_7_affine_minimal_price_on_piece (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        AffineOnSet xf (Set.Ici (t (Fin.last n))) ∧
        ∀ B : ℝ, (∃ l, 0 ≤ l ∧ N.G1 g0 (xf l) ≤ B) →
          ∃ ls : ℝ, 0 ≤ ls ∧ N.G1 g0 (xf ls) ≤ B ∧
            (∀ l, 0 ≤ l → N.G1 g0 (xf l) ≤ B → ls ≤ l) ∧
            (ls = 0 ∨
              (∃ k : Fin n, t k.castSucc < ls ∧ ls ≤ t k.succ ∧
                B < N.G1 g0 (xf (t k.castSucc)) ∧ N.G1 g0 (xf (t k.succ)) ≤ B ∧
                ls = t k.castSucc + (N.G1 g0 (xf (t k.castSucc)) - B) * (t k.succ - t k.castSucc) /
                  (N.G1 g0 (xf (t k.castSucc)) - N.G1 g0 (xf (t k.succ)))) ∨
              (t (Fin.last n) < ls ∧ B < N.G1 g0 (xf (t (Fin.last n))) ∧
                ls = t (Fin.last n) + (N.G1 g0 (xf (t (Fin.last n))) - B) /
                  (N.G1 g0 (xf (t (Fin.last n))) - N.G1 g0 (xf (t (Fin.last n) + 1))))) := by sorry

end CarbonPricingTraffic
