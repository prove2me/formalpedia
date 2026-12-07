-- Prove2me | Theorems.hex_61.hex_bd.Thm_BirkhoffGlobalSection_admissible_sphere_germ
-- name    : BirkhoffGlobalSection.admissible_sphere_germ
-- status  : Proved
-- author  : @arleee
-- created : 2026-12-07T06:53:06.048666+00:00
-- url     : https://prove2.me/theorems/61bd2ec4-b198-5521-bb33-b0bc18bd7014
-- title:
--   Admissible spheres have the contact germ of the standard sphere
-- statement:
--   Let $(f,N)$ be admissible sphere data in the standard contact sphere $(S^3,\xi_0)$, $\xi_0=\ker\lambda$. Then $f$ extends to an equivariant contact embedding of a neighbourhood of the standard sphere $S_0=S^3\cap\{y_3=0\}$: there are an open set $V\supseteq S_0$ with $-V=V$ and a map $\Psi$ such that, for every $y\in V\cap S^3$,
--
--   1. $\Psi$ is smooth at $y$, $\Psi(y)\in S^3$ and $\Psi(-y)=-\Psi(y)$;
--   2. $\Psi$ is a positive contact map at $y$:
--   $$\lambda_{\Psi(y)}(D\Psi_y v)=a\,\lambda_y(v)\quad\text{for all } v\perp y,\ \text{for some } a>0,$$
--   and moreover $\Psi(x)=f(x)$ for $x\in S_0$.
--
--   Admissible data are defined in `BirkhoffGlobalSection_AdmissibleSphere`: $f$ is an odd smooth embedding of $S_0$ with a transverse field $N$, positive tubular Jacobian, and contact form pulling back to a positive multiple of the standard one on tangent vectors and on $N$. The statement is the equivariant form of the uniqueness of contact germs along a surface with prescribed characteristic foliation.
--
--   **Formalization Note** Maps are ambient maps on $\mathbb R^4$, required to be smooth only at points of $V\cap S^3$; the contact condition is `TopLevel.IsContactAt`.
-- source:
--   E. Giroux, Convexité en topologie de contact, Comment. Math. Helv. 66 (1991) 637–677, Proposition II.1.2; H. Geiges, An Introduction to Contact Topology, Cambridge (2008), Theorem 2.5.22 (contact structures inducing the same characteristic foliation on a surface are isotopic near it), here equivariantly and with prescribed conformal factor

import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere
open scoped ContDiff

namespace BirkhoffGlobalSection

theorem admissible_sphere_germ (f N : Phase → Phase) (hA : TopLevel.Admissible f N) :
    ∃ Ψ : Phase → Phase, ∃ V : Set Phase, IsOpen V ∧ SphereFlow.S0 ⊆ V ∧ (∀ y ∈ V, -y ∈ V) ∧
      (∀ x ∈ SphereFlow.S0, Ψ x = f x) ∧
      ∀ y ∈ V ∩ unitThreeSphere, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ unitThreeSphere ∧
        Ψ (-y) = -Ψ y ∧ TopLevel.IsContactAt Ψ y := by
  sorry

end BirkhoffGlobalSection
