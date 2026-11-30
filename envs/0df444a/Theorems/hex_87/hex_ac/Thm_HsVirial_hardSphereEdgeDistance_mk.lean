-- Prove2me | Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
-- name    : HsVirial.hardSphereEdgeDistance_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:29.626335+00:00
-- url     : https://prove2.me/theorems/87aca8ec-f89a-524a-b62e-17555f6d0013
-- title:
--   Hs Virial: hard Sphere Edge Distance mk
-- statement:
--   The Hs Virial construction uses the hard Sphere Edge Distance mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L171-L174
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L171-L174

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereEdgeDistance_mk {V : Type*} {d : Nat}
    (position : V → HSPosition d) (i j : V) :
    hardSphereEdgeDistance position s(i, j) = ‖position i - position j‖ := by sorry

attribute [defeq] HsVirial.hardSphereEdgeDistance_mk
