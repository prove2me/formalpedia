-- Prove2me | Theorems.hex_8f.hex_37.Thm_HsVirial_hardSphereConfiguration_mem_closedBall_of_connected
-- name    : HsVirial.hardSphereConfiguration_mem_closedBall_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:38.74123+00:00
-- url     : https://prove2.me/theorems/8f37e02b-4c69-5a17-943e-b1d7ecdf764b
-- title:
--   Hs Virial: hard Sphere Configuration mem closed Ball of connected
-- statement:
--   The Hs Virial construction uses the hard Sphere Configuration mem closed Ball of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L235-L250
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L235-L250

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

theorem HsVirial.hardSphereConfiguration_mem_closedBall_of_connected
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d)
    (hG : (overlapGraph (hardSphereActiveExact r)).Connected) :
    r ∈ closedBall (0 : HardSphereConfiguration k d) (k : ℝ) := by sorry
