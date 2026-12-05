-- Prove2me | Theorems.hex_66.hex_af.Thm_WeilConjectures_Etale_sheafH_shriek_etaleAug_eq_zero_of_hcMap
-- name    : WeilConjectures.Etale.sheafH_shriek_etaleAug_eq_zero_of_hcMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:52:01.569754+00:00
-- url     : https://prove2.me/theorems/66af9b27-6a10-5a86-a1f6-29d1a0b676bb
-- title:
--   Vanishing on compactly supported cohomology transported to an étale chart
-- statement:
--   Let $i:Z\to\bar X$ be a closed immersion, $a_s:W_s\to\bar X$ étale with an isomorphism of $W_s$ onto the open complement of $i$ compatible with $a_s$, $J:V\to W_s$ and $h:U\to V$ étale, $\ell$ a prime, $\Lambda=\mathbb Z/\ell^{\nu+1}$ and $q\in\mathbb N$. If the map on compactly supported cohomology of the open complement of $i$ induced by $\Lambda_{J\circ h}\to\Lambda_J$ is zero in degree $q$, then the map $H^q\big(\bar X,a_{s!}J_!h_!\Lambda\big)\to H^q\big(\bar X,a_{s!}J_!\Lambda\big)$ induced by the augmentation $h_!\Lambda_U\to\Lambda_V$ is zero.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §8, definition of cohomology with compact support through extension by zero, pp. 80–81 (PDF pp. 96–97). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

theorem WeilConjectures.Etale.sheafH_shriek_etaleAug_eq_zero_of_hcMap
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc Ws V U : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    (as : Ws ⟶ Xb) [AlgebraicGeometry.Etale as] (e : Ws ≅ (openCompl i).toScheme)
    (he : e.hom ≫ jCompl i = as) (J : V ⟶ Ws) [AlgebraicGeometry.Etale J] (h : U ⟶ V)
    [AlgebraicGeometry.Etale h] (ν q : ℕ) (H : hcMap i (shriekGenMap ℓ (J ≫ e.hom) h ν) q = 0) :
    Sheaf.H.map ((shriek as).map ((shriek J).map (etaleAug h (Lam.{0} ℓ ν)))) q = 0 := by sorry
