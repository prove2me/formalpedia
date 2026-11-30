-- Prove2me | Theorems.hex_93.hex_80.Thm_HsVirial_measurable_hardSphereActiveExact_edge
-- name    : HsVirial.measurable_hardSphereActiveExact_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:38.11145+00:00
-- url     : https://prove2.me/theorems/938021d3-2d74-5575-991a-0687ff6a5520
-- title:
--   Hs Virial: measurable hard Sphere Active Exact edge
-- statement:
--   The Hs Virial construction uses the measurable hard Sphere Active Exact edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L102-L122
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L102-L122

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

theorem HsVirial.measurable_hardSphereActiveExact_edge {k d : Nat} [NeZero k]
    (e : Sym2 (Fin k)) :
    Measurable
      (fun r : HardSphereConfiguration k d => hardSphereActiveExact r e) := by sorry
