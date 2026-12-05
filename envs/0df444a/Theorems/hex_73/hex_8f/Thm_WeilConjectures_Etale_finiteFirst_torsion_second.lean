-- Prove2me | Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
-- name    : WeilConjectures.Etale.finiteFirst_torsion_second
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:20.201945+00:00
-- url     : https://prove2.me/theorems/738ff7e2-604e-58f8-9a27-61272107d584
-- title:
--   $\ell$-primary torsion of a second step applied to the degree-zero image of a finite first step
-- statement:
--   Let $K$ be perfect, $i:U\to M$ open, $r:M\to T$ finite, $i_2$, $i_3$ open, $r_2$, $r_3$ proper and locally projective with $r_3i_3=r_2i_2ri$. For every level $x$ and $a\in\mathbb Z$, there is $N$ with $\ell^N$ acting as zero on the cohomology sheaf in degree $a$ of $R(i_2,r_2)_!$ applied to $R^0(i,r)_!\Lambda_{U,x}$ placed in degree $0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.78.2 (tag 0DDD), p. 139 (higher direct images of torsion sheaves are torsion; here the levels $\Lambda_x$ are killed by $\ell^{x+1}$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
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

theorem WeilConjectures.Etale.finiteFirst_torsion_second {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ M₃ E : Scheme.{0}} (wE : E ⟶ Spec (.of K)) (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T)
    [IsFinite r] (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (i₃ : U ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ E) [IsProper r₃]
    [LocallyOfFiniteType (r₃ ≫ wE)] [LocallyOfFiniteType (r₂ ≫ wE)] [TopologicalSpace.NoetherianSpace U]
    (hr : LocallyProjective K r) (hr₂ : LocallyProjective K r₂)
    (hr₃ : LocallyProjective K r₃) (h₄ : i₃ ≫ r₃ = ((i ≫ r) ≫ i₂) ≫ r₂) (x : ℕ) (a : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj
      (((CurveTr.Dsh ℓ U ⋙ RfShriek.higher i r (2 * 0)) ⋙ Sp _ 0).obj x))) = 0 := by sorry
