-- Prove2me | Theorems.hex_6f.hex_51.Thm_SennottDP_BOR_limitFunction_le_passage_stationary
-- name    : SennottDP.BOR.limitFunction_le_passage_stationary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:38:55.569246+00:00
-- url     : https://prove2.me/theorems/6f51e5fd-d11f-4c1c-b1fe-219c54669191
-- title:
--   Lemma 7.4.2 for a stationary policy and a finite set
-- statement:
--   This is Lemma 7.4.2 of Sennott (1999), p. 140, for a stationary policy and a finite target set.
--
--   Assume (SEN2) holds for $z$ with the function $M$, let $J\ge0$ satisfy $J=\lim_{\alpha\to1^-}(1-\alpha)V_\alpha(i)$ for every $i$, and let $h$ be a limit function with $h\ge-L$ ($L\ge0$). Let $e$ be a stationary policy satisfying the ACOI $J+h(k)\ge C(k,e)+\sum_jP_{kj}(e)h(j)$ at every state. If $G$ is a finite set and $e\in\Re(i,G)$, with $T$ the first passage time from $i$ to $G$, then
--   $$h(i)\ \le\ c_{iG}(e)-J\,m_{iG}(e)+\sum_{j\in G}h(j)\,P_e(X_T=j\mid X_0=i).$$
--
--   The finiteness of $G$ replaces the summability condition $\sum_{j\in G}M(j)P_\theta(X_T=j)<\infty$ of the lemma, and the ACOI guarantees that the discounted costs of $e$ are finite. The inequality is the upper half of the argument for Theorem 7.4.3.
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Lemma 7.4.2 (7.23), p. 140

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- Sennott (1999), Lemma 7.4.2, p. 140, for a stationary policy and a finite set: assume (SEN2)
for `z` with `Mf`, `J = lim_{α→1⁻} (1−α)V_α(i)`, `h` a limit function with `h ≥ -L`, and `e` a
stationary policy satisfying the ACOI `J + h(i) ≥ C(i,e) + ∑_j P_{ij}(e) h(j)` (which guarantees
`V_{e,α} < ∞`). If `G` is finite and `e ∈ ℜ(i,G)`, then
`h(i) ≤ c_{iG}(e) − J m_{iG}(e) + ∑_{j∈G} h(j) P_e(X_T = j)`. -/
theorem limitFunction_le_passage_stationary {S Act : Type} [Countable S]
    (M : SennottDP.Discounted.MDC S Act) (z : S) (Mf : S → ℝ) (hM2 : SEN2 M z Mf) (L : ℝ)
    (hL : 0 ≤ L) (J : ℝ) (hJ0 : 0 ≤ J)
    (hJ : ∀ i, Tendsto (fun α : ℝ => ENNReal.ofReal (1 - α) * valueFn M α i) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal J)))
    (h : S → ℝ) (hh : IsLimitFunction M z h) (hhL : ∀ j, -L ≤ h j) (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (i : S) (G : Set S) (hG : G.Finite) (hR : InR e.toPolicy i G) :
    h i ≤ (passageCost e.toPolicy i G).toReal +
      (∑ j ∈ hG.toFinset, (hitDist e.toPolicy i G j).toReal * h j) -
      J * (meanPassage e.toPolicy i G).toReal := by sorry

end SennottDP.BOR
