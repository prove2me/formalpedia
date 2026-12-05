-- Prove2me | Theorems.hex_a1.hex_46.Thm_WeilConjectures_CurveTrace_Nonreduced_reductionInclusion_isHomeomorph
-- name    : WeilConjectures.CurveTrace.Nonreduced.reductionInclusion_isHomeomorph
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:37:40.692376+00:00
-- url     : https://prove2.me/theorems/a146ad91-2ac8-5740-b73b-65fc3539ffed
-- title:
--   The reduction of a scheme is homeomorphic to it
-- statement:
--   For every scheme $P$, the closed immersion $P_{\mathrm{red}}\to P$ is a homeomorphism.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.12.7 (tag 0356), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Topology Order

theorem WeilConjectures.CurveTrace.Nonreduced.reductionInclusion_isHomeomorph (P : Scheme.{0}) :
    IsHomeomorph (reductionInclusion P) := by sorry
