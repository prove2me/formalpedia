-- Prove2me | Theorems.hex_c1.hex_73.Thm_TimePriorityAuction_sec5_multiwinner_payoffs
-- name    : TimePriorityAuction.sec5_multiwinner_payoffs
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:47.012861+00:00
-- url     : https://prove2.me/theorems/c173fb04-370c-5864-9947-3efe75bd8b44
-- title:
--   Section 5 — with n_w head-started winners, winner i is first w.p. (k_i/K_w)(1 − (K_l/K)e^{−λTK_w}), loser j w.p. (k_j/K)e^{−λTK_w}
-- statement:
--   Section 5 (arXiv:2512.10094v3, p. 17). With $n_w,n_l\ge1$, $\lambda>0$, $T\ge0$, independent arrival times $X\sim\mathrm{Exp}(k\lambda)$ for every winner and loser (all $k>0$), winners' effective time $X-T$, losers' $X$, and the earliest effective arrival capturing the opportunity: winner $i$ is first with probability $\frac{k_w^{(i)}}{K_w}(1-\frac{K_l}{K}e^{-\lambda TK_w})$ and loser $j$ with probability $\frac{k_l^{(j)}}{K}e^{-\lambda TK_w}$, where $K_w,K_l$ are the winners' and losers' totals and $K=K_w+K_l$. These give the continuation payoffs $u_w^{(i)}$, $u_l^{(j)}$ of the paper.
--
--   Differences from the source:
--   - reading: 'Under exponential random delays, continuation payoffs are given by …' (no success event stated) → a player succeeds when its effective arrival time (winners X − T, losers X) is the earliest; reason: the Section 4 rule (p. 15) with 'each [winner] receiving the same time advantage' (p. 16)
--   - encoding: tie rule unspecified → a player is first when its effective time is ≤ every other player's; reason: ties have probability 0
--   - encoding: X_i(k_i) ∼ Exp(k_i λ) with k_i ∈ R+ (p. 13) → every rate k_j λ > 0 (hypotheses 0 < k_j, 0 < λ), law expMeasure (k_j λ); reason: Exp(0) is not a probability distribution; the formula needs positive rates
--   - encoding: continuation payoffs V·Pr(win) − C k → the win probabilities themselves; reason: the payoff is V times the win probability minus the cost by definition (p. 13); stating the probabilities is equivalent
--   - generalization: N ≥ 3 in the paper's standing model assumptions → any n_w,n_l ≥ 1 (including n_w+n_l=2); reason: the exponential-race identities hold for every nonempty winner and loser population, and the paper's N ≥ 3 case is a special case
-- source:
--   arXiv:2512.10094v3, Section 5 (multi-winner continuation payoffs), p. 17

import Mathlib


set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TimePriorityAuction

/-- **Section 5, multi-winner continuation payoffs** (arXiv:2512.10094v3, p. 17). Winners
`Sum.inl i` and losers `Sum.inr j` have independent earliest timestamps
`X a ∼ Exp(k_a λ)`; every winner's effective arrival time is `X − T`, every loser's is `X`, and
a player captures the opportunity when its effective arrival time is earliest. With
`K_w = ∑ winners' k`, `K_l = ∑ losers' k`, `K = K_w + K_l`:
* winner `i` is first with probability `(k_i / K_w)(1 − (K_l / K) exp(−λ T K_w))`;
* loser `j` is first with probability `(k_j / K) exp(−λ T K_w)`. -/
theorem sec5_multiwinner_payoffs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (lam T : ℝ)
    (hlam : 0 < lam) (hT : 0 ≤ T) (k : Fin nw ⊕ Fin nl → ℝ) (hk : ∀ a, 0 < k a)
    (X : Fin nw ⊕ Fin nl → Ω → ℝ) (hXm : ∀ a, Measurable (X a)) (hind : iIndepFun X P)
    (hlaw : ∀ a, P.map (X a) = expMeasure (k a * lam)) :
    let eff : Fin nw ⊕ Fin nl → Ω → ℝ := fun a ω => Sum.elim (fun _ => X a ω - T) (fun _ => X a ω) a
    let Kw := ∑ i, k (Sum.inl i)
    let Kl := ∑ j, k (Sum.inr j)
    (∀ i : Fin nw, P.real {ω | ∀ a, a ≠ Sum.inl i → eff (Sum.inl i) ω ≤ eff a ω} =
        k (Sum.inl i) / Kw * (1 - Kl / (Kw + Kl) * Real.exp (-(lam * T * Kw)))) ∧
    (∀ j : Fin nl, P.real {ω | ∀ a, a ≠ Sum.inr j → eff (Sum.inr j) ω ≤ eff a ω} =
        k (Sum.inr j) / (Kw + Kl) * Real.exp (-(lam * T * Kw))) := by sorry

end TimePriorityAuction
