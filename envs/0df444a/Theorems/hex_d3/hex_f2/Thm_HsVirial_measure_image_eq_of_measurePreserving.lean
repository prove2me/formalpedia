-- Prove2me | Theorems.hex_d3.hex_f2.Thm_HsVirial_measure_image_eq_of_measurePreserving
-- name    : HsVirial.measure_image_eq_of_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:11.04377+00:00
-- url     : https://prove2.me/theorems/d3f292ea-e7d0-5df2-aa53-eb1efde3160e
-- title:
--   Hs Virial: measure image eq of measure Preserving
-- statement:
--   A measure-preserving measurable equivalence preserves the volume of every
--   measurable subset.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L94-L100
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L94-L100

import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.measure_image_eq_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (h : MeasurePreserving e μ ν) {s : Set α} (hs : MeasurableSet s) :
    ν (e '' s) = μ s := by sorry
