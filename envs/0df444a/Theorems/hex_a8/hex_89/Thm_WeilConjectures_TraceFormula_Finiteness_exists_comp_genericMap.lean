-- Prove2me | Theorems.hex_a8.hex_89.Thm_WeilConjectures_TraceFormula_Finiteness_exists_comp_genericMap
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_comp_genericMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:29.200853+00:00
-- url     : https://prove2.me/theorems/a8893cf7-e3ba-515c-aaf3-45f48403f631
-- title:
--   Field points at the generic point factor through the function field
-- statement:
--   Let $X$ be integral and smooth of relative dimension 1 over a field. Every morphism $s:\operatorname{Spec}\Omega\to X$ ($\Omega$ a field) whose point is the generic point factors as $\eta\circ\xi$ for some $\xi:\operatorname{Spec}\Omega\to\operatorname{Spec}k(X)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts

open WeilConjectures
open CategoryTheory AlgebraicGeometry Topology
open WeilConjectures.Etale
variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

theorem WeilConjectures.TraceFormula.Finiteness.exists_comp_genericMap {Ω : Type} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ X)
    (hs : s default = genericPoint X) :
    ∃ ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField, ξ ≫ genericMap X = s := by sorry
