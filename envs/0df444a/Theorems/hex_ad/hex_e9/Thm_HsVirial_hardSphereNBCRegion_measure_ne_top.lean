-- Prove2me | Theorems.hex_ad.hex_e9.Thm_HsVirial_hardSphereNBCRegion_measure_ne_top
-- name    : HsVirial.hardSphereNBCRegion_measure_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:29.421276+00:00
-- url     : https://prove2.me/theorems/ade98915-5cd7-5ccc-b8c0-1509e1feeb4a
-- title:
--   Hs Virial: hard Sphere NBCRegion measure ne top
-- statement:
--   The Hs Virial construction uses the hard Sphere NBCRegion measure ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L302-L315
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L302-L315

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

theorem HsVirial.hardSphereNBCRegion_measure_ne_top {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    (volume : Measure (HardSphereConfiguration k d))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := d)) T) ≠ ∞ := by sorry
