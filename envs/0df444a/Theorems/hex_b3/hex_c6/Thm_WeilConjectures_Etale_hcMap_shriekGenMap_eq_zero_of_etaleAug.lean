-- Prove2me | Theorems.hex_b3.hex_c6.Thm_WeilConjectures_Etale_hcMap_shriekGenMap_eq_zero_of_etaleAug
-- name    : WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_etaleAug
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:26.052414+00:00
-- url     : https://prove2.me/theorems/b3c653fd-fd9d-56a6-aad7-d4ae2c9c6337
-- title:
--   From the augmentation form to the generator form of the compactly supported map
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). Let $i:Z\to\bar X$ be a closed immersion, $g:V_1\to\bar X\setminus Z$ and $h:W\to V_1$ étale, and $r\in\mathbb N$. If the map $H^r(\bar X,\bar\jmath_!g_!h_!\Lambda)\to H^r(\bar X,\bar\jmath_!g_!\Lambda)$ induced by the augmentation $h_!\Lambda\to\Lambda$ is zero, then the map $H^r(\bar X,\bar\jmath_!\Lambda_{gh})\to H^r(\bar X,\bar\jmath_!\Lambda_g)$ induced by the generator map is zero.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

theorem WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_etaleAug
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {V₁ W : Scheme.{0}} (g : V₁ ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] (ν r : ℕ)
    (H : ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj ((shriek g).obj
        ((shriek h).obj (const W (zmodAb (ℓ ^ (ν + 1))))))) r,
      x.comp (Ext.mk₀ ((shriek (jCompl i)).map ((shriek g).map
        (etaleAug h (zmodAb (ℓ ^ (ν + 1))))))) (add_zero r) = 0) :
    hcMap i (shriekGenMap ℓ g h ν) r = 0 := by sorry
