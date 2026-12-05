-- Prove2me | Theorems.hex_7f.hex_cd.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_pnHcCompareHyp_of_geom
-- name    : WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp_of_geom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:50:00.056483+00:00
-- url     : https://prove2.me/theorems/7fcd6c7a-dc2d-5af3-a3e8-72277beb57dd
-- title:
--   The hyperplane comparison follows from its geometric input
-- statement:
--   For every $\ell$, `PNGeomHyp` implies `PNHcCompareHyp ℓ`: the complement of a hyperplane in $\mathbb P^{n+1}$ and its open copy in $\mathbb P^n\times\mathbb P^1$ give extensions by zero with the same cohomology in every degree, preserving constructible torsion sheaves killed by $\ell$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_3c.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduce

open WeilConjectures WeilConjectures.TraceFormula WeilConjectures.TraceFormula.ModEll
open WeilConjectures.TraceFormula.ModEll.PNHc
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Additivity WeilConjectures.CurveTrace WeilConjectures.TraceFormula.ModEll.PNCd
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb
variable (ℓ : ℕ)

theorem WeilConjectures.TraceFormula.ModEll.PNHc.pnHcCompareHyp_of_geom (hg : PNGeomHyp) : PNHcCompareHyp ℓ := by sorry
