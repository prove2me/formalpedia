-- Prove2me | Theorems.hex_73.hex_9a.Thm_TimePriorityAuction_sec4_timeboost_payoffs
-- name    : TimePriorityAuction.sec4_timeboost_payoffs
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:33.07727+00:00
-- url     : https://prove2.me/theorems/739a15d8-b65d-5def-8222-5dd3bad667ae
-- title:
--   Section 4 — a head start T for the winner in an exponential race gives the general model's winner and loser win probabilities
-- statement:
--   Section 4 (arXiv:2512.10094v3, p. 15). Let the winner's earliest timestamp $X_w\sim\mathrm{Exp}(k_w\lambda)$ and loser $j$'s $X_\ell^{(j)}\sim\mathrm{Exp}(k_l^{(j)}\lambda)$ be independent ($k_w,k_l^{(j)},\lambda>0$), and the winner's effective arrival time be $X_w-T$. The winner succeeds ($X_w-T\le\min_jX_\ell^{(j)}$) with probability $1-\frac{\sum_jk_l^{(j)}}{k_w+\sum_jk_l^{(j)}}e^{-k_w\lambda T}$, and loser $j$ succeeds ($X_\ell^{(j)}<\min_{-j}X_\ell^{(-j)}$ and $X_\ell^{(j)}\le X_w-T$) with probability $\frac{k_l^{(j)}}{k_w+\sum_{j'}k_l^{(j')}}e^{-k_w\lambda T}$; the continuation payoffs are $V$ times these minus $Ck$, coinciding with the general model.
--
--   Differences from the source:
--   - encoding: X_i(k_i) ∼ Exp(k_i λ) with k_i ∈ R+ (p. 13) → every rate k_j λ > 0 (hypotheses 0 < k_j, 0 < λ), law expMeasure (k_j λ); reason: Exp(0) is not a probability distribution; the formula needs positive rates
--   - encoding: continuation payoffs V·Pr(win) − C k → the win probabilities themselves; reason: the payoff is V times the win probability minus the cost by definition (p. 13); stating the probabilities is equivalent
--   - generalization: N − 1 ≥ 2 losers and a time advantage T (> 0 in the auction) → any m ≥ 1 losers and T ≥ 0; reason: the identities hold for every m ≥ 1 and T ≥ 0; the paper's case is a special case
-- source:
--   arXiv:2512.10094v3, Section 4 (Timeboost continuation payoffs), p. 15

import Mathlib


set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TimePriorityAuction

/-- **Section 4, Timeboost continuation payoffs** (arXiv:2512.10094v3, p. 15). The auction winner's
earliest timestamp `X none ∼ Exp(k_w λ)` and loser `j`'s earliest timestamp `X (some j) ∼ Exp(k_j λ)`
are independent; the winner's effective arrival time is `X_w − T`. Then
* the winner succeeds (`X_w − T ≤ min_j X_j`) with probability
  `1 − (∑_j k_j)/(k_w + ∑_j k_j) · exp(−k_w λ T)`;
* loser `j` succeeds (`X_j < min_{j' ≠ j} X_{j'}` and `X_j ≤ X_w − T`) with probability
  `k_j/(k_w + ∑_{j'} k_{j'}) · exp(−k_w λ T)`.
The payoffs are `V` times these probabilities minus the cost. -/
theorem sec4_timeboost_payoffs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (hm : 1 ≤ m) (lam T : ℝ) (hlam : 0 < lam) (hT : 0 ≤ T)
    (kw : ℝ) (hkw : 0 < kw) (kl : Fin m → ℝ) (hkl : ∀ j, 0 < kl j)
    (X : Option (Fin m) → Ω → ℝ) (hXm : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw_w : P.map (X none) = expMeasure (kw * lam))
    (hlaw_l : ∀ j, P.map (X (some j)) = expMeasure (kl j * lam)) :
    P.real {ω | ∀ j, X none ω - T ≤ X (some j) ω} =
        1 - (∑ j, kl j) / (kw + ∑ j, kl j) * Real.exp (-(kw * lam * T)) ∧
    ∀ j : Fin m,
      P.real {ω | (∀ j', j' ≠ j → X (some j) ω < X (some j') ω) ∧
          X (some j) ω ≤ X none ω - T} =
        kl j / (kw + ∑ j', kl j') * Real.exp (-(kw * lam * T)) := by sorry

end TimePriorityAuction
