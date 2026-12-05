-- Prove2me | Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite
-- name    : WeilConjectures.Etale.finiteFirst_isLE_composite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:16.195351+00:00
-- url     : https://prove2.me/theorems/980dd894-7dd0-5fcd-a86a-1a311ff4bbcd
-- title:
--   Boundedness of the compactly supported image of a finite first step followed by a step of fibre dimension $e$
-- statement:
--   Let $K$ be perfect, $i:U\to M$ open, $r:M\to T$ finite, $i_2:T\to M_2$ open, $r_2:M_2\to E$ proper and locally projective, $E$ locally Noetherian, fibres of $r_2i_2$ of dimension $\le e$, $\ell$ invertible on $E$. For every level $x$, the complex $R(i_2,r_2)_!R(i,r)_!\Lambda_{U,x}$ is concentrated in degrees $\le 2e$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 8.8, p. 94; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–219. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.finiteFirst_isLE_composite {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {U M T M₂ E : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (r : M ⟶ T) [IsFinite r]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂] [IsLocallyNoetherian E]
    (hr₂ : LocallyProjective K r₂) (e : ℕ) (he : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ e)
    (hE : IsUnit (ℓ : Γ(E, ⊤))) (x : ℕ) :
    ((lerayShriekAb i₂ r₂).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x))).IsLE
      ((2 * e : ℕ) : ℤ) := by sorry
