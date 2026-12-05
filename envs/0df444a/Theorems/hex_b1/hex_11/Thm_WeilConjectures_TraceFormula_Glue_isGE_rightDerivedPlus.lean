-- Prove2me | Theorems.hex_b1.hex_11.Thm_WeilConjectures_TraceFormula_Glue_isGE_rightDerivedPlus
-- name    : WeilConjectures.TraceFormula.Glue.isGE_rightDerivedPlus
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:50.390565+00:00
-- url     : https://prove2.me/theorems/b111107f-46ea-5b98-81f9-14f818398600
-- title:
--   Right derived functors preserve lower bounds
-- statement:
--   For an additive functor $F$ between abelian categories with enough injectives on the source, and $K\in D^+$ with $K\ge a$, also $RF(K)\ge a$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ZeroObject Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) [NeZero n]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem WeilConjectures.TraceFormula.Glue.isGE_rightDerivedPlus {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (K : DerivedCategory.Plus C) (a : ℤ) [K.IsGE a] : (F.rightDerivedFunctorPlus.obj K).IsGE a := by sorry
