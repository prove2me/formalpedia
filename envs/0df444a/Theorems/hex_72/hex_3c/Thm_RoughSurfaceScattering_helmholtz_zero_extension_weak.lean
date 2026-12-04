-- Prove2me | Theorems.hex_72.hex_3c.Thm_RoughSurfaceScattering_helmholtz_zero_extension_weak
-- name    : RoughSurfaceScattering.helmholtz_zero_extension_weak
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:07:48.947486+00:00
-- url     : https://prove2.me/theorems/723c8a31-d4eb-5a00-a31d-b926e15074bf
-- title:
--   The zero extension of a Helmholtz solution with vanishing Cauchy data is a continuous weak solution
-- statement:
--   Let $c<d$ and $k>0$. Let $v\in C^2$ solve $\Delta v+k^2v=0$ in the slab $S=\{c<x_2<d\}$, and suppose $v\to0$ and $\partial_{x_2}v\to0$ as $x\to(t,c)$ within $S$, for every $t$. Let $w=v$ on $\{x_2>c\}$ and $w=0$ otherwise. Then:
--   - $w$ is continuous on $\{x_2<d\}$;
--   - $\int w\,(\Delta\varphi+k^2\varphi)\,dx=0$ for every smooth, compactly supported $\varphi$ with $\operatorname{supp}\varphi\subseteq\{x_2<d\}$.
--
--   *Proof sketch.*
--   1. Continuity: on $\{x_2>c\}$ and on $\{x_2<c\}$ it is clear. At $(t,c)$ it follows from $v\to0$ within $S$ and $w=0$ below.
--   2. Uniform convergence: since $\operatorname{supp}\varphi$ is compact, it lies in $\{x_2\le d-\delta\}$ and in $\{|x_1|\le R\}$. By compactness of $[-R,R]$, the pointwise limits $v,\partial_2v\to0$ at boundary points hold uniformly on $[-R,R]\times(c,c+\eta)$.
--   3. Green's second identity on $\{c+\varepsilon<x_2\}$, using $\Delta v=-k^2v$, gives
--   $$\int_{x_2>c+\varepsilon}v(\Delta\varphi+k^2\varphi)=\int_{x_2=c+\varepsilon}(\varphi\,\partial_2v-v\,\partial_2\varphi)\,dx_1.$$
--   4. Let $\varepsilon\to0$. The right side tends to $0$ by uniform convergence. The left side tends to $\int w(\Delta\varphi+k^2\varphi)$ because $v$ is bounded near the boundary on the support.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.4 (extension by zero across a line with vanishing Cauchy data); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 2.1 (Green's identities).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_zero_extension_weak (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d)
    (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ContinuousOn (fun x : R2 => if c < x 1 then v x else 0) {x | x 1 < d} ∧
    ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ {x | x 1 < d} →
      ∫ x, (if c < x 1 then v x else 0) * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0 := by
  sorry

end RoughSurfaceScattering
