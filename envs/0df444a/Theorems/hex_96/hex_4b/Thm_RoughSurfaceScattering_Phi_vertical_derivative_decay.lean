-- Prove2me | Theorems.hex_96.hex_4b.Thm_RoughSurfaceScattering_Phi_vertical_derivative_decay
-- name    : RoughSurfaceScattering.Phi_vertical_derivative_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T02:01:52.493617+00:00
-- url     : https://prove2.me/theorems/964b58d9-2168-5b69-a0e8-c4dc627b1378
-- title:
--   Decay of vertical derivatives of the 2-D Helmholtz fundamental solution
-- statement:
--   Let $k>0$, $M$, and $F(z)=\Phi_k(z,0)=\tfrac i4H_0^{(1)}(k|z|)$. Write $\rho=(1+|z_1|)^{-3/2}$, $e_2=(0,1)$, and let $|u|\le1$. There are $R$ and $C$ such that for $|z_1|\ge R$ and $|z_2|\le M$ the following are all $\le C\rho$:
--   - the $e_2$-directional derivative (in the outermost variable) of $F$, $DF$, $D^2F$, $D(DF\cdot u)$ and $D^2(DF\cdot u)$;
--   - $\|D(\partial_2F)\|$ and $\|D^2(\partial_2F)\|$.
--
--   This is the kernel input for `Phi_vertical_difference_decay`, whose assembly is the mean value theorem along vertical segments.
--
--   *Proof sketch.*
--   1. $F=f(|z|)$ with $f(r)=\tfrac i4H_0^{(1)}(kr)$.
--   2. Each quantity is a finite sum of terms $f^{(m)}(r)\cdot Q(z)$. Every $Q$ carries a factor $z_2/r$ or $1/r$ coming from the $e_2$-derivative of $r=|z|$ or of the unit vector $z/r$, and these factors are $O(1/|z_1|)$.
--   3. By the Hankel asymptotics (DLMF 10.17), $f^{(m)}(r)=O(r^{-1/2})$ for $r\ge1$ and $m\le4$. Hence every term is $O(r^{-3/2})\le O((1+|z_1|)^{-3/2})$.
-- source:
--   NIST DLMF 10.17 (Hankel asymptotics) and 10.6 (derivatives); S. N. Chandler-Wilde, Math. Methods Appl. Sci. 20 (1997) 813-840; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Decay of vertical (`e₂`-directional) derivatives of the fundamental solution
`z ↦ Φ_k(z,0)` and of its derivatives, at large horizontal distance and bounded heights. -/
theorem Phi_vertical_derivative_decay (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → |z 1| ≤ M → ∀ u : R2, ‖u‖ ≤ 1 →
      ‖fderiv ℝ (fun z => Phi k z 0) z (pt 0 1)‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z') z (pt 0 1)‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z') z'') z (pt 0 1)‖ ≤
        C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' u) z'') z (pt 0 1)‖ ≤
        C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z''' => fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' u)
          z'') z''') z (pt 0 1)‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' (pt 0 1)) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => Phi k z 0) z' (pt 0 1)) z'') z‖ ≤
        C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
