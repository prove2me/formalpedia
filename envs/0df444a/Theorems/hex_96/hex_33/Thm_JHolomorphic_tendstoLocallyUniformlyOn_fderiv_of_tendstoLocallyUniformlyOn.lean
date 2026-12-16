-- Prove2me | Theorems.hex_96.hex_33.Thm_JHolomorphic_tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
-- name    : JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:01:24.860981+00:00
-- url     : https://prove2.me/theorems/9633e481-b8a0-5ec6-9e87-992e7ab36c09
-- title:
--   Locally uniformly convergent pseudoholomorphic maps converge in C1-loc
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $O\subseteq E$ open, and $J_\nu\to J$ in $C^\infty_{loc}(O)$ smooth almost complex structures on $O$. Let $U\subseteq\mathbb{C}$ be open and $u_\nu:U\to E$ maps of class $C^1$ which are $J_\nu$-holomorphic. Suppose $u_\nu\to v$ locally uniformly on $U$, where $v:U\to O$ is continuous. Then $v$ is $C^\infty$ and $J$-holomorphic on $U$, and $Du_\nu\to Dv$ locally uniformly on $U$.
--
--   No energy bound is assumed. This upgrades $C^0_{loc}$ closeness of pseudoholomorphic curves (for nearby almost complex structures) to $C^1$ closeness on compact subsets of the domain.
--
--   **Formalization Note** $J$-holomorphicity is `JHolomorphic.IsJHolomorphicOn`, convergence of the structures is `JHolomorphic.TendstoCInftyLocOn` on $O$, and the derivatives are `fderiv ℝ`. $E$ lives in `Type`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; C. Wendl, Lectures on Symplectic Field Theory, Prop. 9.1

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic maps is locally uniform `C¹` convergence. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional
space `E`, `U ⊆ ℂ` open, and `u_ν` `C¹` maps that are `J_ν`-holomorphic on `U`. If `u_ν → v` locally
uniformly on `U`, where `v` is continuous with values in `O`, then `v` is smooth and `J`-holomorphic on
`U`, and `Du_ν → Dv` locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O)
    (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ)
    (hU : IsOpen U) (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U)
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν)) (v : ℂ → E) (hv : ContinuousOn v U)
    (hvO : MapsTo v U O) (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ContDiffOn ℝ ∞ v U ∧ IsJHolomorphicOn J U v ∧
      TendstoLocallyUniformlyOn (fun ν => fderiv ℝ (u ν)) (fderiv ℝ v) atTop U := by
  sorry

end JHolomorphic
