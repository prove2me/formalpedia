-- Prove2me | Theorems.hex_c9.hex_19.Thm_WeilConjectures_Etale_EtaleTransposition_compactPairing_etaleRestrict_transpose
-- name    : WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_transpose
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:41.075902+00:00
-- url     : https://prove2.me/theorems/c919f549-2d7c-599f-81c5-0d4dc819a85e
-- title:
--   Transposition of étale restriction and the étale trace under the compact pairing
-- statement:
--   $Q=\mathbb Q_\ell/\mathbb Z_\ell$, and $Q_X$ is the constant sheaf. For $a:W\to P$ étale, a trace $\operatorname{Tr}:H^n(P,a_!Q_W)\to Q$ and $r+s=n$, the compact pairing of $x\in\operatorname{Ext}^s_W(G,Q_W)$ and $y\in H^r(P,a_!G)$ is $\langle x,y\rangle=\operatorname{Tr}(y\circ a_!x)$ (Yoneda product). Let $u:U\to W$ be étale and $\operatorname{Tr}_U=\operatorname{Tr}\circ\operatorname{Tr}_u$. For $x\in\operatorname{Ext}^s_W(G,Q_W)$ and $y\in H^r(P,(au)_!u^*G)$: $\langle u^*x,y\rangle_U=\langle x,\operatorname{Tr}_u(y)\rangle$, where $\operatorname{Tr}_u:H^r(P,(au)_!u^*G)\to H^r(P,a_!G)$ is induced by the counit of $u_!\dashv u^*$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, (6.2.7.1)–(6.2.7.3), trace of an étale morphism, PDF p. 272–273. J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_86.Def_WeilConjectures_Etale_EtaleTransposition_EtaleShriekTrace

set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.EtaleTransposition.compactPairing_etaleRestrict_transpose
    (ℓ : ℕ) [Fact ℓ.Prime] {P W U : Scheme.{0}} (a : W ⟶ P) [Etale a] (u : U ⟶ W) [Etale u]
    {G : SmallEtaleAbelianSheaf W} {r s n : ℕ} (h : r + s = n)
    (Tr : SmallEtaleCohomology P ((shriek a).obj (qSh ℓ W)) n →+ QlZl ℓ)
    (x : Ext G (qSh ℓ W) s)
    (y : SmallEtaleCohomology P ((shriek (u ≫ a)).obj ((restr u).obj G)) r) :
    WeilConjectures.Etale.EtaleTransposition.compactPairing ℓ (u ≫ a) h
        (WeilConjectures.Etale.EtaleTransposition.etaleTopTrace ℓ a u Tr)
        (WeilConjectures.Etale.EtaleTransposition.etaleRestrictExt ℓ u x) y =
      WeilConjectures.Etale.EtaleTransposition.compactPairing ℓ a h Tr x
        (WeilConjectures.Etale.EtaleTransposition.compactEtaleTrace a u G r y) := by sorry
