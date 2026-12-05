-- Prove2me | Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
-- name    : RoughSurfaceScattering.Phi_vertical_difference_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T01:56:17.652964+00:00
-- url     : https://prove2.me/theorems/7e073cc3-a261-5202-863b-a4193d4fb1d0
-- title:
--   Decay of vertical differences of the 2-D Helmholtz fundamental solution
-- statement:
--   Let $k>0$, $M\ge0$, and $F(z)=\Phi_k(z,0)=\tfrac i4H_0^{(1)}(k|z|)$ on $\mathbb R^2$. Write $\rho=(1+|w_1|)^{-3/2}$ and $e_2=(0,1)$, and let $|u|\le1$. There are $R$ and $C$ such that whenever $w_1=w'_1$, $|w_1|\ge R$ and $|w_2|,|w'_2|\le M$:
--   - **differences** $|F(w)-F(w')|$, $\|DF(w)-DF(w')\|$, $\|D^2F(w)-D^2F(w')\|$, $\|D(DF\cdot u)(w)-D(DF\cdot u)(w')\|$ and $\|D^2(DF\cdot u)(w)-D^2(DF\cdot u)(w')\|$ are all $\le C\rho$;
--   - **vertical derivative** $|\partial_2F(w)|$, $\|D\partial_2F(w)\|$ and $\|D^2\partial_2F(w)\|$ are all $\le C\rho$.
--
--   This is the kernel input for `Gimp_far_mirror_difference_decay`, whose assembly is pure chain-rule bookkeeping.
--
--   *Proof sketch.*
--   1. By the fundamental theorem of calculus in the vertical direction, each difference is $\int_{w'_2}^{w_2}$ of a vertical derivative. So it suffices to bound $\partial_2 D^jF$ for $j\le3$.
--   2. $F$ is radial, $F=f(|z|)$ with $f(r)=\tfrac i4H_0^{(1)}(kr)$. Every derivative $\partial_2D^jF$ is a finite sum of terms $f^{(m)}(r)\cdot P(z)/r^{l}$, each carrying at least one factor $z_2/r$ or $1/r$, which is $O(1/|w_1|)$.
--   3. The Hankel asymptotics give $f^{(m)}(r)=O(r^{-1/2})$ for $r\ge1$ (DLMF 10.17). Hence every term is $O(r^{-3/2})$, and $r\ge|w_1|$.
-- source:
--   S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840; NIST DLMF 10.17 (Hankel asymptotics) and 10.6 (derivatives); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Decay of vertical differences of the fundamental solution `z ↦ Φ_k(z,0)` and of its
vertical derivative, at large horizontal distance and bounded heights. -/
theorem Phi_vertical_difference_decay (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ R C : ℝ, ∀ w w' : R2, w 0 = w' 0 → R ≤ |w 0| → |w 1| ≤ M → |w' 1| ≤ M →
      ∀ u : R2, ‖u‖ ≤ 1 →
      ‖Phi k w 0 - Phi k w' 0‖ ≤ C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => Phi k z 0) w - fderiv ℝ (fun z => Phi k z 0) w'‖ ≤ C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z') w -
          fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z') w'‖ ≤ C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' u) w -
          fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' u) w'‖ ≤ C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' u) z'') w -
          fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' u) z'') w'‖ ≤
        C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => Phi k z 0) w (pt 0 1)‖ ≤ C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' (pt 0 1)) w‖ ≤ C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' (pt 0 1)) z'') w‖ ≤
        C * (1 + |w 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
