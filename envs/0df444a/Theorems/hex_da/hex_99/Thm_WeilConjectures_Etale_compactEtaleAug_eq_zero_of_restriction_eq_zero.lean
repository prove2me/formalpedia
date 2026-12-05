-- Prove2me | Theorems.hex_da.hex_99.Thm_WeilConjectures_Etale_compactEtaleAug_eq_zero_of_restriction_eq_zero
-- name    : WeilConjectures.Etale.compactEtaleAug_eq_zero_of_restriction_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:29.17548+00:00
-- url     : https://prove2.me/theorems/da99973e-586c-5ce4-9b28-a1f03d039679
-- title:
--   Vanishing of compactly supported transition maps from vanishing of restrictions, by duality
-- statement:
--   $Q=\mathbb Q_\ell/\mathbb Z_\ell$, and $Q_X$ is the constant sheaf. For $U=\bar X\setminus Z$ (inclusion $\bar\jmath$), a trace $\operatorname{Tr}:H^{2d}(\bar X,\bar\jmath_!Q_U)\to Q$ and a sheaf $F$ on $U$, trace duality (Lean `TraceDuality`) means: for $r+s=2d$, $y\mapsto(x\mapsto\operatorname{Tr}(x\circ\bar\jmath_!y))$ is a bijection $\operatorname{Ext}^s_U(F,Q_U)\cong\operatorname{Hom}(H^r(\bar X,\bar\jmath_!F),Q)$. $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$.
--
--   Let $i:Z\to\bar X$ be a closed immersion, $u:U\to\bar X\setminus Z$ étale, $\operatorname{Tr}$ a trace in degree $2d$ for which trace duality holds for the constant sheaf $\Lambda$, and $r+s=2d$. If the restriction $H^s(\bar X\setminus Z,\Lambda)\to H^s(U,\Lambda)$ is zero, then the map $H^r(\bar X,\bar\jmath_!u_!\Lambda)\to H^r(\bar X,\bar\jmath_!\Lambda)$ induced by the augmentation $u_!\Lambda\to\Lambda$ is zero.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, reformulation of local acyclicity without henselizations: the image of $H^0$ of geometric fibres, its dual in $H^2_c$, and the trace, pp. 147–148 (PDF pp. 163–164). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

theorem WeilConjectures.Etale.compactEtaleAug_eq_zero_of_restriction_eq_zero
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {U : Scheme.{0}} (u : U ⟶ (openCompl i).toScheme) [Etale u] (ν d : ℕ)
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ)
    (hD : TraceDuality ℓ i d Tr (const (openCompl i).toScheme (Lam.{0} ℓ ν)))
    {r s : ℕ} (h : r + s = 2 * d)
    (hE : ∀ z : Hfin ℓ (openCompl i).toScheme ν s, pullbackFin ℓ u ν s z = 0)
    (y : SmallEtaleCohomology Xb
      ((shriek (jCompl i)).obj ((shriek u).obj (const U (Lam.{0} ℓ ν)))) r) :
    Sheaf.H.map ((shriek (jCompl i)).map (etaleAug u (Lam.{0} ℓ ν))) r y = 0 := by sorry
