-- Prove2me | Theorems.hex_7d.hex_76.Thm_WeilConjectures_Etale_CurveCd_topologicalKrullDim_nu_le
-- name    : WeilConjectures.Etale.CurveCd.topologicalKrullDim_nu_le
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:17:05.438402+00:00
-- url     : https://prove2.me/theorems/7d764ccc-5758-55ba-8f9c-e685a7beef43
-- title:
--   The normalization of the smooth locus does not increase dimension
-- statement:
--   Let $K$ be algebraically closed and $c:Z\to\operatorname{Spec}K$ proper. The normalization of $Z$ in its smooth locus has topological Krull dimension at most $\dim Z$.
-- source:
--   Standard fact (the normalization is integral over $Z$, and integral morphisms do not raise dimension); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CurveCd
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem WeilConjectures.Etale.CurveCd.topologicalKrullDim_nu_le :
    topologicalKrullDim (c.smoothLocus.ι).normalization ≤ topologicalKrullDim Z := by sorry
