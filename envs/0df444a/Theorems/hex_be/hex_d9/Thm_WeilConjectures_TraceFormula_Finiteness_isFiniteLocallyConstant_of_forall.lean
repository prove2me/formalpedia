-- Prove2me | Theorems.hex_be.hex_d9.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_of_forall
-- name    : WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_forall
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:53:45.683896+00:00
-- url     : https://prove2.me/theorems/bed97b8a-555a-5ee1-bd1e-3cf7f05622da
-- title:
--   Local triviality criterion
-- statement:
--   If every point of $X$ lies in the image of an étale $U\to X$ over which $G$ becomes isomorphic to a constant sheaf with finite value, then $G$ is finite locally constant.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessRadicialLcc

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_forall {X : Scheme.{u}} (G : SmallEtaleAbelianSheaf X)
    (H : ∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X) (_ : Etale f) (M : Ab.{u + 1})
      (_ : Finite (ToType M)), x ∈ Set.range f ∧
        Nonempty ((smallEtalePullback f).obj G ≅ constSh U M)) :
    IsFiniteLocallyConstant G := by sorry
