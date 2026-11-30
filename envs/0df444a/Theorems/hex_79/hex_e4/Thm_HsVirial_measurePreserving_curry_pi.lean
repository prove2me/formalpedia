-- Prove2me | Theorems.hex_79.hex_e4.Thm_HsVirial_measurePreserving_curry_pi
-- name    : HsVirial.measurePreserving_curry_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:16.144714+00:00
-- url     : https://prove2.me/theorems/79e4bda2-4b85-580c-96c2-d66e8e19ee11
-- title:
--   Hs Virial: measure Preserving curry pi
-- statement:
--   A finite product of finite product measures is unchanged by currying.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L20-L39
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean#L20-L39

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

theorem HsVirial.measurePreserving_curry_pi
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α).symm
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => μ)))
      (Measure.pi (fun _ : ι × κ => μ)) := by sorry
