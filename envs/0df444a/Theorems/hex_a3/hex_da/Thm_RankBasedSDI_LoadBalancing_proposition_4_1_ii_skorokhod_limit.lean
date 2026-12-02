-- Prove2me | Theorems.hex_a3.hex_da.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_skorokhod_limit
-- name    : RankBasedSDI.LoadBalancing.proposition_4_1_ii_skorokhod_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:28:41.595257+00:00
-- url     : https://prove2.me/theorems/a3da76b3-e57b-528f-9d7f-5977038adb7c
-- title:
--   Prop. 4.1(ii): limits of reflected paths are reflected
-- statement:
--   **Limits of reflected paths are reflected** (the Skorokhod-map step in the proof of Proposition 4.1(ii)).
--
--   Let $\Gamma$ be the one-dimensional Skorokhod map on the half-line, $\Gamma(y) = (y + z, z)$ with regulator
--
--   $$
--   z(t) = \sup_{s\in[0,t]} y^-(s), \qquad y^- = \max(-y, 0).
--   $$
--
--   For $n \in \mathbb N$ let $u^n, x^n, \ell^n : [0,\infty) \to \mathbb R$ satisfy $(x^n, \ell^n) = \Gamma(u^n)$, that is, $\ell^n(t) = \sup_{s \le t} (u^n)^-(s)$ and $x^n = u^n + \ell^n$. Let $u, x, \ell$ be continuous on $[0,\infty)$, and assume that
--
--   1. $u^n \to u$ uniformly on every compact interval $[0,t]$;
--   2. $x^n(t) \to x(t)$ and $\ell^n(t) \to \ell(t)$ for every $t \ge 0$.
--
--   Then $(x, \ell) = \Gamma(u)$:
--
--   $$
--   x(t) = u(t) + \ell(t), \qquad \ell(t) = \sup_{s\in[0,t]} u^-(s) \qquad (t \ge 0),
--   $$
--
--   and consequently $\ell$ is nondecreasing on $[0,\infty)$ and $\int_{[0,\infty)} x(t)\, d\ell(t) = 0$.
--
--   In the proof of Proposition 4.1(ii) this is applied to $(\hat X^n_i, \hat L^n_i) = \Gamma(\hat U^n_i)$. It identifies the limit $(X_i, L_i)$ as $\Gamma(U_i)$, which by Lemma 4.2 yields the reflected equation together with the complementarity condition $\int_0^\infty X_i\, dL_i = 0$ required of a weak solution of (SDIR).
--
--   **Formalization Note** The regulator is the mission's `skorokhodReg`, and complementarity is `StieltjesComplementary` (the Lebesgue–Stieltjes integral against $\ell$ extended by $0$ to the negative half-line). Uniform convergence is stated as: for every $t \ge 0$ and $\varepsilon > 0$, eventually $|u^n(s) - u(s)| < \varepsilon$ for all $s \in [0,t]$.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii): 'The map Γ is continuous in the topology of uniform convergence on compact. Hence, by (4.9), (X_i,L_i)=Γ(U_i), and then by Lemma 4.2 ...'

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem proposition_4_1_ii_skorokhod_limit (un xn ln : ℕ → ℝ → ℝ) (u x l : ℝ → ℝ)
    (hu : ContinuousOn u (Set.Ici 0)) (hx : ContinuousOn x (Set.Ici 0))
    (hl : ContinuousOn l (Set.Ici 0))
    (hreg : ∀ n t, 0 ≤ t → ln n t = skorokhodReg (un n) t ∧ xn n t = un n t + ln n t)
    (hun : ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ s ∈ Set.Icc 0 t, |un n s - u s| < ε)
    (hxn : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => xn n t) atTop (𝓝 (x t)))
    (hln : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => ln n t) atTop (𝓝 (l t))) :
    (∀ t : ℝ, 0 ≤ t → x t = u t + l t ∧ l t = skorokhodReg u t) ∧
      MonotoneOn l (Set.Ici 0) ∧ StieltjesComplementary x l := by sorry

end RankBasedSDI.LoadBalancing
