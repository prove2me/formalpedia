-- Prove2me | Theorems.hex_b4.hex_cd.Thm_WeilConjectures_TraceFormula_Glue_exists_forget_rightDerived_iso
-- name    : WeilConjectures.TraceFormula.Glue.exists_forget_rightDerived_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:25:01.57116+00:00
-- url     : https://prove2.me/theorems/b4cd2e98-ba27-5cbb-ba1d-adbee8a91162
-- title:
--   Derived pushforward forgets coefficients
-- statement:
--   Here `Sheaves Y n` is the category of étale sheaves of $\mathbb Z/n$-modules on $Y$. For $f:Y\to X$ and $M$ in $D^+$ of $\mathbb Z/n$-sheaves on $Y$, there is $M'$ in $D^+$ of abelian sheaves isomorphic to $M$ with coefficients forgotten, such that forgetting coefficients in `RΛ` $(M)$ gives $Rf_*(M')$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_b0.Def_WeilConjectures_TraceFormula_GlueCtfLineCompare

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Glue
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject Opposite
open CategoryTheory.Abelian
open WeilConjectures.Etale
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) [NeZero n] {X Y : Scheme.{0}} (f : Y ⟶ X)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.TraceFormula.Glue.exists_forget_rightDerived_iso (M : DerivedCategory.Plus (Sheaves Y n)) :
    ∃ M' : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y),
      Nonempty (DerivedCategory.Plus.ι.obj M' ≅
        (forgetFunctor Y n).mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj M)) ∧
      Nonempty ((forgetFunctor X n).mapDerivedCategory.obj
          (DerivedCategory.Plus.ι.obj ((RΛ n f).obj M)) ≅
        DerivedCategory.Plus.ι.obj ((Proj.derivedPush f).obj M')) := by sorry
