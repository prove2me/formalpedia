-- Prove2me | Theorems.hex_86.hex_34.Thm_RankBasedSDI_LoadBalancing_ctight_of_couplingConverges
-- name    : RankBasedSDI.LoadBalancing.ctight_of_couplingConverges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:05:06.685602+00:00
-- url     : https://prove2.me/theorems/8634355d-c897-5551-b011-b74e3c78e8a6
-- title:
--   Convergence to a continuous limit implies C-tightness
-- statement:
--   **Convergence to a continuous limit implies C-tightness.**
--
--   Let $Z^n = (Z^n_t)_{t \ge 0}$, $n \in \mathbb N$, be $\mathbb R^m$-valued processes on a probability space $(\Omega, \mathcal F, P)$ whose paths are almost surely right-continuous on $[0,\infty)$, and let $Z = (Z_t)_{t\ge 0}$ be an $\mathbb R^m$-valued process on a probability space $(\Omega', \mathcal F', P')$ whose paths are almost surely continuous on $[0,\infty)$. Suppose that $Z^n \Rightarrow Z$ in the coupling sense: on some probability space there are processes $Y^n \overset{d}{=} Z^n$ (for all large $n$) with càdlàg paths and $Y \overset{d}{=} Z$ such that, almost surely,
--
--   $$
--   \|Y^n - Y\|^*_t = \sup_{0 \le s \le t} \|Y^n_s - Y_s\| \longrightarrow 0 \qquad \text{for every } t \ge 0 .
--   $$
--
--   Then the sequence $(Z^n)$ is **C-tight**: for every $t \ge 0$,
--
--   $$
--   \lim_{K\to\infty} \limsup_{n\to\infty} P\big(\|Z^n\|^*_t > K\big) = 0,
--   \qquad
--   \lim_{\delta \downarrow 0} \limsup_{n\to\infty} P\big(w_t(Z^n,\delta) > \varepsilon\big) = 0 \quad (\varepsilon > 0),
--   $$
--
--   where $w_t(f,\delta) = \sup\{\|f(u) - f(s)\| : u,s \in [0,t],\ |u-s| \le \delta\}$ is the modulus of continuity.
--
--   This is the standard fact (Jacod–Shiryaev, Proposition VI.3.26) that a sequence converging in law in $D(\mathbb R_+, \mathbb R^m)$ to a process with continuous paths is C-tight. In Atar–Ichiba (§4, proofs of Lemma 4.4 and Proposition 4.1(i)) it is used to pass from the convergence in law of the rescaled primitives $(\hat E^N, \hat S^N)$ to their C-tightness.
--
--   **Formalization Note** Laws are compared on the product σ-algebra of paths indexed by $\mathbb R_{\ge 0}$; the suprema $\|\cdot\|^*_t$ and $w_t$ are taken in $[0,\infty]$ with the $\ell^1$ norm, as in the mission's definitions `supDist`, `modulus`, `IsCTight` and `CouplingConverges`. Right-continuity of the $Z^n$ is assumed so that these suprema over uncountably many times are determined by countably many of them.
-- source:
--   Jacod–Shiryaev, Limit Theorems for Stochastic Processes (2nd ed.), Proposition VI.3.26; used in Atar–Ichiba, arXiv:2409.15121v1, §4 (proofs of Lemma 4.4 and Proposition 4.1(i))

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem ctight_of_couplingConverges {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P'] {m : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (Zlim : Ω' → ℝ → Fin m → ℝ)
    (hZ : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (fun s => Z n ω s i) (Set.Ici t) t)
    (hlim : ∀ᵐ ω ∂P', ∀ i : Fin m, ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0))
    (h : CouplingConverges P P' Z Zlim) :
    IsCTight P Z := by sorry

end RankBasedSDI.LoadBalancing
