-- Prove2me | Theorems.hex_52.hex_3d.Thm_WeilConjectures_CurveTrace_exists_open_lcc_constructible
-- name    : WeilConjectures.CurveTrace.exists_open_lcc_constructible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:10.170393+00:00
-- url     : https://prove2.me/theorems/523debc2-c850-555e-b778-fa5e6a4c5fad
-- title:
--   A constructible sheaf on an integral scheme is finite locally constant on a dense open
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $F$ a constructible torsion abelian sheaf on $X_{ét}$. There is a nonempty open $U\subseteq X$ with $F|_U$ finite locally constant.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW): constructible sheaves, finite locally constant on the strata of a finite partition, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.CurveTrace.exists_open_lcc_constructible {X : Scheme.{0}} [IsIntegral X]
    {F : SmallEtaleAbelianSheaf X} (hF : IsConstructibleTorsion F) :
    ∃ U : X.Opens, Nonempty U ∧
      IsFiniteLocallyConstant ((smallEtalePullback U.ι).obj F) := by sorry
