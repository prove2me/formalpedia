-- Prove2me | Theorems.hex_d5.hex_29.Thm_RankBasedSDI_LoadBalancing_proposition_3_1_comparison
-- name    : RankBasedSDI.LoadBalancing.proposition_3_1_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:27:59.364783+00:00
-- url     : https://prove2.me/theorems/d529e361-48eb-53d3-85d3-cfb25db31b7e
-- title:
--   Proof of Proposition 3.1: the comparison $\|X(t)-Y(t)\|^2\le0$ for reflected paths with monotone drift difference
-- statement:
--   This is the deterministic comparison argument in the proof of Proposition 3.1 (pathwise uniqueness for (SDI) and (SDIR)) of Atar and Ichiba. It is stated for a single sample path; pathwise uniqueness follows by applying it to two solutions driven by the same Brownian motion, for which the Brownian terms cancel in the difference.
--
--   Let $X,Y,L,M,\beta,\gamma:[0,\infty)\to\mathbb R^N$ satisfy:
--
--   1. $X$ and $Y$ are continuous with values in $\mathbb R^N_+$;
--   2. each $L_i$ and $M_i$ is continuous and nondecreasing with $L_i(0)=M_i(0)=0$, and the complementarity conditions $\int_{[0,\infty)}X_i\,dL_i=0$ and $\int_{[0,\infty)}Y_i\,dM_i=0$ hold;
--   3. each $\beta_i,\gamma_i$ is Lebesgue integrable on every interval $[0,t]$;
--   4. for all $t\ge0$ and $i\in[N]$, the difference $V=X-Y$ satisfies
--   $$V_i(t)=\int_0^t\big(\beta_i(s)-\gamma_i(s)\big)\,ds+L_i(t)-M_i(t);$$
--   5. the monotonicity inequality (3.2) holds: for a.e. $s\ge0$,
--   $$\sum_{i=1}^N\big(X_i(s)-Y_i(s)\big)\big(\beta_i(s)-\gamma_i(s)\big)\le0 .$$
--
--   Then $X(t)=Y(t)$ for every $t\ge0$.
--
--   In the paper this is the identity $\tfrac12\|V(t)\|^2=\int_0^tV\cdot[(\beta-\gamma)ds+dL-dM]$ followed by the observation that each term on the right is nonpositive: the drift term by (3.2), and the boundary terms because $X_i\,dL_i=0$, $Y_i\,dM_i=0$ and $X,Y\ge0$. Together with (3.2) for the rank-based drift sets (milestone `eq_3_2`) it gives pathwise uniqueness of $X$ for (SDI) (take $L=M=0$) and (SDIR).
--
--   **Formalization Note** Paths are functions $\mathbb R\to\mathbb R^N$ used on $[0,\infty)$. The complementarity condition is `StieltjesComplementary`, a lintegral against the Stieltjes measure of the regulator extended by $0$ to $(-\infty,0)$. The condition $V(0)=0$ is the case $t=0$ of item 4.
-- source:
--   Atar & Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load Balancing Model, arXiv:2409.15121v1, Section 3, proof of Proposition 3.1 (pp. 8-9): the display for (1/2)||V(t)||^2 and the reduction to (3.2)

import Mathlib
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace RankBasedSDI.LoadBalancing

theorem proposition_3_1_comparison {N : ℕ} (X Y L M β γ : ℝ → Fin N → ℝ)
    (hX : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0))
    (hY : ∀ i, ContinuousOn (fun t => Y t i) (Set.Ici 0))
    (hXnn : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ X t i)
    (hYnn : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ Y t i)
    (hL : ∀ i, IsC0Up (fun t => L t i)) (hM : ∀ i, IsC0Up (fun t => M t i))
    (hLc : ∀ i, StieltjesComplementary (fun t => X t i) (fun t => L t i))
    (hMc : ∀ i, StieltjesComplementary (fun t => Y t i) (fun t => M t i))
    (hβ : ∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => β s i) (Set.Icc 0 t))
    (hγ : ∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => γ s i) (Set.Icc 0 t))
    (heq : ∀ t : ℝ, 0 ≤ t → ∀ i, X t i - Y t i =
      (∫ s in (0 : ℝ)..t, β s i) - (∫ s in (0 : ℝ)..t, γ s i) + L t i - M t i)
    (hmono : ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))),
      ∑ i, (X s i - Y s i) * (β s i - γ s i) ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → X t = Y t := by sorry

end RankBasedSDI.LoadBalancing
