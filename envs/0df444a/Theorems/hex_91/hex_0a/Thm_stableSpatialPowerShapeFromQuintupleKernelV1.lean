-- Prove2me | Theorems.hex_91.hex_0a.Thm_stableSpatialPowerShapeFromQuintupleKernelV1
-- name    : stableSpatialPowerShapeFromQuintupleKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:19:35.326662+00:00
-- url     : https://prove2.me/theorems/910a1b02-b6cf-510d-87ad-dc958a1336c4
-- title:
--   The stable spatial power kernel from the quintuple jump kernel
-- statement:
--   If the two height projections of the ladder potentials and the positive jump intensity have their stable power densities, the spatial quintuple-law kernel has the asserted triple power density. Projection, replacement of the three densities, the triangular affine coordinate change, and factoring the constants give the formula.
-- source:
--   Kyprianou (2006), Exercise 7.4(iv): stable spatial density kernel.

import Theorems.hex_0c.hex_f3.Thm_quintupleJumpRectangleSpatialMarginalV1
import Theorems.hex_08.hex_04.Thm_quintupleHeightKernelReplaceThreeDensitiesV1
import Theorems.hex_d0.hex_66.Thm_tripleSpatialCoordinatesChangeLebesgueKernelV1
import Theorems.hex_79.hex_e9.Thm_stableTripleSeparateRenewalAndJumpConstantsV1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem stableSpatialPowerShapeFromQuintupleKernelV1
    (U D : Measure (NNReal × ℝ)) [SFinite D] (Pi : Measure ℝ) [SFinite Pi]
    (a b α C E J : ℝ) (hC : 0 < C) (hE : 0 < E) (hJ : 0 < J)
    (hUp : U.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun u : ℝ => ENNReal.ofReal (C*u^(a-1))))
    (hDown : D.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun d : ℝ => ENNReal.ofReal (E*d^(b-1))))
    (hJump : Pi.restrict (Ioi 0) = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun z : ℝ => ENNReal.ofReal (J*z^(-α-1))))
    (x : ℝ) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    (∫⁻ sh : NNReal × ℝ in {sh : NNReal × ℝ | 0 ≤ sh.2 ∧ sh.2 ≤ x},
      (∫⁻ td : NNReal × ℝ in {td : NNReal × ℝ | 0 ≤ td.2},
        (if x-sh.2 ∈ Ay ∧ x-sh.2+td.2 ∈ Av then
          Pi {z : ℝ | 0 < z-(x-sh.2+td.2) ∧ z-(x-sh.2+td.2) ∈ Au} else 0) ∂D) ∂U)
    = ENNReal.ofReal (C*E*J) *
      (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
        (∫⁻ v : ℝ in Av ∩ Ici y,
          (∫⁻ u : ℝ in Au ∩ Ioi 0,
            ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+α))) ∂volume) ∂volume) ∂volume) := by sorry
