-- Prove2me | Theorems.hex_9b.hex_4f.Thm_HsVirial_integral_abs_hardSphereOmega_eq_sum_volume
-- name    : HsVirial.integral_abs_hardSphereOmega_eq_sum_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:45.819136+00:00
-- url     : https://prove2.me/theorems/9b4f781f-3cc0-5f6b-bc76-0016a604f9d3
-- title:
--   Hs Virial: integral abs hard Sphere Omega eq sum volume
-- statement:
--   The Hs Virial construction uses the integral abs hard Sphere Omega eq sum volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L437-L457
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L437-L457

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

theorem HsVirial.integral_abs_hardSphereOmega_eq_sum_volume
    {k d : Nat} [NeZero k] :
    (∫ r : HardSphereConfiguration k d, |hardSphereOmega r|) =
      ∑ T ∈ treeUniverse (V := Fin k),
        (volume : Measure (HardSphereConfiguration k d)).real
          (nbcRegion (V := Fin k)
            (hardSphereActiveExact (k := k) (d := d)) T) := by sorry
