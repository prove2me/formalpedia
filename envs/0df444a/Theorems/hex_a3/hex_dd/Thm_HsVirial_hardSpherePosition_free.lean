-- Prove2me | Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
-- name    : HsVirial.hardSpherePosition_free
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:28.667877+00:00
-- url     : https://prove2.me/theorems/a3ddcff1-a53a-5bb5-a1d9-282742132a8d
-- title:
--   Hs Virial: hard Sphere Position free
-- statement:
--   The Hs Virial construction uses the hard Sphere Position free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L59-L69
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L59-L69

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

theorem HsVirial.hardSpherePosition_free {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) (i : Fin (k - 1)) :
    hardSpherePosition r (hardSphereFreeParticleIndex i) = r i := by sorry
