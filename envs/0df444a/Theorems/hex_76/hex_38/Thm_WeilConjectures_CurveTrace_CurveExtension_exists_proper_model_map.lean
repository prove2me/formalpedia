-- Prove2me | Theorems.hex_76.hex_38.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_proper_model_map
-- name    : WeilConjectures.CurveTrace.CurveExtension.exists_proper_model_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:14.32989+00:00
-- url     : https://prove2.me/theorems/7638a4ca-a47b-5d54-bfc7-5917a1af9510
-- title:
--   A smooth curve maps to the proper model of its function field
-- statement:
--   Let $X$ be integral, smooth of relative dimension $1$ over a perfect infinite field $k$ (universe $0$). There is a proper curve model $M$ of $k(X)/k$ and a $k$-morphism $X\to M$ compatible with the identification of function fields.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 43.6 (tag 0BXW): a reduced separated scheme of finite type of dimension $\le1$ has a projective compactification with finitely many boundary points, whose local rings are discrete valuation rings, p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open CategoryTheory AlgebraicGeometry AlgebraicCurve
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k))
variable [SmoothOfRelativeDimension 1 c] [PerfectField k] [Infinite k]

theorem WeilConjectures.CurveTrace.CurveExtension.exists_proper_model_map :
    letI : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ∃ (M : CurveModel k X.functionField) (g : X ⟶ M.C),
      g ≫ M.toBase = c ∧ genericMap X ≫ g =
        Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ genericMap M.C := by sorry
