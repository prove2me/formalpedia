-- Prove2me | Theorems.hex_80.hex_99.Thm_HsVirial_hardSphereMayerKernel_zero_of_not_connected
-- name    : HsVirial.hardSphereMayerKernel_zero_of_not_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:44.381063+00:00
-- url     : https://prove2.me/theorems/80994818-0158-548d-8654-4c19e80254ef
-- title:
--   Hs Virial: hard Sphere Mayer Kernel zero of not connected
-- statement:
--   The Hs Virial construction uses the hard Sphere Mayer Kernel zero of not connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L252-L261
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L252-L261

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

theorem HsVirial.hardSphereMayerKernel_zero_of_not_connected
    {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d)
    (hG : ¬(overlapGraph (hardSphereActiveExact r)).Connected) :
    mayerKernel (hardSphereActiveExact r) = 0 := by sorry
