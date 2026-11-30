-- Prove2me | Theorems.hex_d0.hex_e8.Thm_HsVirial_hardSphereOmega_zero_of_not_mem_closedBall
-- name    : HsVirial.hardSphereOmega_zero_of_not_mem_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:22.21417+00:00
-- url     : https://prove2.me/theorems/d0e811d2-0175-5c12-97f1-1614c42a5066
-- title:
--   Hs Virial: hard Sphere Omega zero of not mem closed Ball
-- statement:
--   The Hs Virial construction uses the hard Sphere Omega zero of not mem closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L291-L300
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L291-L300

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

theorem HsVirial.hardSphereOmega_zero_of_not_mem_closedBall
    {k d : Nat} [NeZero k]
    {r : HardSphereConfiguration k d}
    (hr : r ∉ closedBall (0 : HardSphereConfiguration k d) (k : ℝ)) :
    hardSphereOmega r = 0 := by sorry
