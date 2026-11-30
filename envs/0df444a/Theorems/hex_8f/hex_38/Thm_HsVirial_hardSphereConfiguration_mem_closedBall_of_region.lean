-- Prove2me | Theorems.hex_8f.hex_38.Thm_HsVirial_hardSphereConfiguration_mem_closedBall_of_region
-- name    : HsVirial.hardSphereConfiguration_mem_closedBall_of_region
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:18.90714+00:00
-- url     : https://prove2.me/theorems/8f38c970-cf2a-5f43-8178-69f16fd159b1
-- title:
--   Hs Virial: hard Sphere Configuration mem closed Ball of region
-- statement:
--   The Hs Virial construction uses the hard Sphere Configuration mem closed Ball of region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L277-L289
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L277-L289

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

theorem HsVirial.hardSphereConfiguration_mem_closedBall_of_region
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d)
    {T : Finset (Sym2 (Fin k))}
    (hr : r ∈ nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := d)) T) :
    r ∈ closedBall (0 : HardSphereConfiguration k d) (k : ℝ) := by sorry
