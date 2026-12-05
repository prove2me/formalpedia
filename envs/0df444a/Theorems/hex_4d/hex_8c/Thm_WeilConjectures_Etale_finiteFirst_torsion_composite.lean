-- Prove2me | Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite
-- name    : WeilConjectures.Etale.finiteFirst_torsion_composite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:18.775455+00:00
-- url     : https://prove2.me/theorems/4d8c215c-ab4a-5ec1-8faa-8bf59d25772b
-- title:
--   $\ell$-primary torsion of the iterated compactly supported image of constant levels
-- statement:
--   Let $K$ be perfect, $i:U\to M$, $i_2$, $i_3$ open immersions, $r$, $r_2$, $r_3$ proper and locally projective with $r_3i_3=r_2i_2ri$ ($U$ Noetherian, of finite type over $K$). For every level $x$ and degree $a\in\mathbb Z$, there is $N$ with $\ell^N$ acting as zero on the cohomology sheaf in degree $a$ of $R(i_2,r_2)_!R(i,r)_!\Lambda_{U,x}$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.78.2 (tag 0DDD), p. 139 (higher direct images of torsion sheaves are torsion; here the levels $\Lambda_x$ are killed by $\ell^{x+1}$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_ea.hex_6a.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficients

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.finiteFirst_torsion_composite {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ M₃ E : Scheme.{0}} (wE : E ⟶ Spec (.of K)) (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T)
    [IsProper r] (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (i₃ : U ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (r₃ ≫ wE)] [LocallyOfFiniteType (r₂ ≫ wE)] [TopologicalSpace.NoetherianSpace U]
    (hr : LocallyProjective K r) (hr₂ : LocallyProjective K r₂)
    (hr₃ : LocallyProjective K r₃) (h₄ : i₃ ≫ r₃ = ((i ≫ r) ≫ i₂) ≫ r₂) (x : ℕ) (a : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)))) = 0 := by sorry
