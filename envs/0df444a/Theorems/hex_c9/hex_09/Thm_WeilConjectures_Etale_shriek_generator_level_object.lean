-- Prove2me | Theorems.hex_c9.hex_09.Thm_WeilConjectures_Etale_shriek_generator_level_object
-- name    : WeilConjectures.Etale.shriek_generator_level_object
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T13:10:19.957514+00:00
-- url     : https://prove2.me/theorems/c90923d0-a504-5343-ac0d-d5b6c0ea1a54
-- title:
--   The terms of the generator diagram
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). For an étale $j:V\to U$ and $\nu\in\mathbb N$, the $\nu$-th term of the generator diagram is $\Lambda_j$ placed in degree $0$ of $D^+(U_{\mathrm{et}})$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriek_generator_level_object
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] {U V : Scheme.{0}}
    (j : V ⟶ U) [hj : Etale j] (ν : ℕ) :
    (CurveTr.Dsh ℓ U ⋙ restr j ⋙ shriekSh j ⋙
      DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj ν =
      (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj
        (shriekGen ℓ j ν) := by sorry
