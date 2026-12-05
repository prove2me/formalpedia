-- Prove2me | Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
-- name    : WeilConjectures.Etale.finiteFirst_isLE_second
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:16.839917+00:00
-- url     : https://prove2.me/theorems/bc3b2965-09d7-5372-abef-5fc12182fb7b
-- title:
--   Boundedness of a second step applied to the degree-zero image of a finite first step
-- statement:
--   Let $i:U\to M$ be an open immersion and $r:M\to T$ finite, $i_2:T\to M_2$ open, $r_2:M_2\to E$ proper and locally projective over a perfect field $K$, $E$ locally Noetherian, fibres of $r_2i_2$ of dimension $\le e$, $\ell$ invertible on $E$. For every level $x$, $R(i_2,r_2)_!$ of the sheaf $R^0(i,r)_!\Lambda_{U,x}$ placed in degree $0$ is concentrated in degrees $\le 2e$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 8.8, p. 94. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.finiteFirst_isLE_second {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ E : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T) [IsFinite r]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂] [IsLocallyNoetherian E]
    (hr₂ : LocallyProjective K r₂) (e : ℕ) (he : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ e)
    (hE : IsUnit (ℓ : Γ(E, ⊤))) (x : ℕ) :
    ((lerayShriekAb i₂ r₂).obj (((CurveTr.Dsh ℓ U ⋙ RfShriek.higher i r (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE
      ((2 * e : ℕ) : ℤ) := by sorry
