-- Prove2me | Theorems.hex_b8.hex_a9.Thm_TrotterError_theorem_9
-- name    : TrotterError.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:50.88658+00:00
-- url     : https://prove2.me/theorems/b8a99f73-7cf3-5f0b-afc9-6bbe93aa9a58
-- title:
--   Theorem 9 — order conditions of Trotter error: S = e^{tH}+O(t^{p+1}), T = O(τ^p), E = O(τ^p), M = O(t^{p+1}) are equivalent
-- statement:
--   Let $H$ be an operator and $S,T,E,M:\mathbb R\to\mathbb C^{\iota\times\iota}$ infinitely differentiable with, for all $t$,
--   $$S(t)=e^{tH}+\int_0^td\tau\,e^{(t-\tau)H}S(\tau)T(\tau)=\exp_{\mathcal T}\Big(\int_0^td\tau\,(H+E(\tau))\Big)=e^{tH}(I+M(t)),$$
--   the time-ordered exponential meaning $S(0)=I$ and $S'(\tau)=(H+E(\tau))S(\tau)$. Then for every $p\in\mathbb N$ the following are equivalent: (1) $S(t)-e^{tH}=O(t^{p+1})$; (2) $T(\tau)=O(\tau^p)$; (3) $E(\tau)=O(\tau^p)$; (4) $M(t)=O(t^{p+1})$ (order conditions as $\tau\to0$).
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
--   - encoding: time-ordered exponential exp_T(∫_0^t dτ G(τ)) → the evolution U with U(0) = I and U'(τ) = G(τ)U(τ) for all τ ∈ ℝ (`IsTimeOrderedEvolution`, `expT` = the chosen such U); reason: the paper's own definition (Section 2.2, p. 10); for continuous G the evolution exists and is unique
--   - encoding: infinitely differentiable → `ContDiff ℝ (⊤ : ℕ∞)`; reason: C^∞ in Mathlib's notation
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Theorem 9, p. 18

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Theorem 9** (Order conditions of Trotter error), arXiv:1912.08854v3, p. 18. Let `H` be an
operator and `S, T, E, M` infinitely differentiable operator-valued functions on `ℝ` with, for all
`t`, `S(t) = e^{tH} + ∫_0^t dτ e^{(t−τ)H} S(τ) T(τ) = exp_T(∫_0^t dτ (H + E(τ))) = e^{tH}(I + M(t))`
(36), the time-ordered exponential being the solution `S(0) = I`, `S' = (H + E) S`. Then for every
`p : ℕ` the following are equivalent: (1) `S(t) = e^{tH} + O(t^{p+1})`; (2) `T(τ) = O(τ^p)`;
(3) `E(τ) = O(τ^p)`; (4) `M(t) = O(t^{p+1})` (order conditions as `τ → 0`, Section 3.3). -/
theorem theorem_9 {ι : Type} [Fintype ι] [DecidableEq ι] (H : Op ι) (S T E M : ℝ → Op ι)
    (hS : ContDiff ℝ (⊤ : ℕ∞) S) (hT : ContDiff ℝ (⊤ : ℕ∞) T) (hE : ContDiff ℝ (⊤ : ℕ∞) E)
    (hM : ContDiff ℝ (⊤ : ℕ∞) M)
    (hadd : ∀ t : ℝ, S t = eT t H + ∫ τ in (0 : ℝ)..t, eT (t - τ) H * S τ * T τ)
    (hexp : IsTimeOrderedEvolution (fun τ => H + E τ) S)
    (hmul : ∀ t : ℝ, S t = eT t H * (1 + M t)) (p : ℕ) :
    [OrderCond (fun t => S t - eT t H) (p + 1), OrderCond T p, OrderCond E p,
      OrderCond M (p + 1)].TFAE := by sorry

end TrotterError
