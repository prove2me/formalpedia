-- Prove2me | Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
-- name    : HsVirial.hardSpherePosition_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:27.264163+00:00
-- url     : https://prove2.me/theorems/7baeb9d9-b771-562b-9edf-f28c4b772ee2
-- title:
--   Hs Virial: hard Sphere Position zero
-- statement:
--   The Hs Virial construction uses the hard Sphere Position zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L54-L56
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L54-L56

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

theorem HsVirial.hardSpherePosition_zero {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) : hardSpherePosition r 0 = 0 := by sorry
