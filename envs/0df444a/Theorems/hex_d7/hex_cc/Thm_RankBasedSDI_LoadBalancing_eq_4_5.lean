-- Prove2me | Theorems.hex_d7.hex_cc.Thm_RankBasedSDI_LoadBalancing_eq_4_5
-- name    : RankBasedSDI.LoadBalancing.eq_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:45:34.185074+00:00
-- url     : https://prove2.me/theorems/d7cce642-7e95-5d51-850a-d19966df7b24
-- title:
--   (4.5): $z(t)\le\|y\|^*_t$ and $w_t(z,\delta)\le w_t(y,\delta)$ for the Skorokhod regulator
-- statement:
--   This is display (4.5) of Atar and Ichiba: the two elementary bounds on the regulator of the one-dimensional Skorokhod map.
--
--   Let $y\in D(\mathbb R_+,\mathbb R)$ be a Skorokhod path (right-continuous with left limits on $[0,\infty)$), and let $z$ be the regulator of the Skorokhod map $\Gamma(y)=(x,z)$,
--   $$z(t)=\sup_{s\in[0,t]}y^-(s),\qquad y^-=\max(-y,0).$$
--   Write $\|y\|^*_t=\sup_{s\in[0,t]}|y(s)|$ and $w_t(f,\delta)=\sup\{|f(u)-f(s)|:u,s\in[0,t],\ |u-s|\le\delta\}$ for the modulus of continuity. Then for $t\ge0$ and $\delta>0$,
--   $$z(t)\le\|y\|^*_t,\qquad w_t(z,\delta)\le w_t(y,\delta).$$
--
--   These bounds transfer tightness and C-tightness from the free path $y$ to the regulator $z$, and hence to the reflected path $x=y+z$. In the paper they give C-tightness of the scaled idle times $\hat L^n$ and queue lengths $\hat X^n$ from that of $\hat U^n$ (proof of Lemma 4.4(iii)).
--
--   **Formalization Note** The sup-norm and the modulus are the platform's `supDist` and `modulus` for one-dimensional paths (`Fin 1`), valued in $[0,\infty]$. The paper states (4.5) for $t>0$; the case $t=0$ is included.
-- source:
--   Atar & Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load Balancing Model, arXiv:2409.15121v1, Section 4.1, display (4.5) (p. 11)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem eq_4_5 (y : ℝ → ℝ) (hy : IsCadlag y) (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    ENNReal.ofReal (skorokhodReg y t) ≤ supDist (fun s (_ : Fin 1) => y s) (fun _ _ => 0) t ∧
    modulus (fun s (_ : Fin 1) => skorokhodReg y s) t δ ≤
      modulus (fun s (_ : Fin 1) => y s) t δ := by sorry

end RankBasedSDI.LoadBalancing
