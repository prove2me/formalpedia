-- Prove2me | Theorems.hex_51.hex_ed.Thm_WeilConjectures_Etale_refine_shriekGenMap
-- name    : WeilConjectures.Etale.refine_shriekGenMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:53.992701+00:00
-- url     : https://prove2.me/theorems/51ed9bea-d026-5b75-8a63-662a5ef1b79f
-- title:
--   Vanishing and factorizations of generator maps survive refinement
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). Let $a:W_0\to U$, $h:U_2\to W_0$ and $t:U'\to U_2$ be étale and $H$ a functor from abelian sheaves on $U$ to a category with zero morphisms. If $H(\Lambda_{a\circ h}\to\Lambda_a)=0$, then $H(\Lambda_{a\circ h\circ t}\to\Lambda_a)=0$; and if $H(\Lambda_{a\circ h}\to\Lambda_a)=\beta\circ\alpha$ through an object $L$, then $H(\Lambda_{a\circ h\circ t}\to\Lambda_a)=\beta\circ\alpha'$ for some $\alpha'$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.refine_shriekGenMap (ℓ : ℕ) [Fact ℓ.Prime] {U W₀ U₂ U' : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (h : U₂ ⟶ W₀) [AlgebraicGeometry.Etale h] (t : U' ⟶ U₂)
    [AlgebraicGeometry.Etale t] {C : Type*} [Category C] [HasZeroMorphisms C]
    (H : SmallEtaleAbelianSheaf U ⥤ C) (ν : ℕ) :
    (H.map (shriekGenMap ℓ a h ν) = 0 → H.map (shriekGenMap ℓ a (t ≫ h) ν) = 0) ∧
      ∀ (L : C) (α : H.obj (shriekGen ℓ (h ≫ a) ν) ⟶ L) (β : L ⟶ H.obj (shriekGen ℓ a ν)),
        α ≫ β = H.map (shriekGenMap ℓ a h ν) →
          ∃ α' : H.obj (shriekGen ℓ ((t ≫ h) ≫ a) ν) ⟶ L,
            α' ≫ β = H.map (shriekGenMap ℓ a (t ≫ h) ν) := by sorry
