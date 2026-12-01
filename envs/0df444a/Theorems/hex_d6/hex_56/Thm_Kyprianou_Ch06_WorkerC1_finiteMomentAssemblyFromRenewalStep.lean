-- Prove2me | Theorems.hex_d6.hex_56.Thm_Kyprianou_Ch06_WorkerC1_finiteMomentAssemblyFromRenewalStep
-- name    : Kyprianou.Ch06.WorkerC1.finiteMomentAssemblyFromRenewalStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:14:07.520705+00:00
-- url     : https://prove2.me/theorems/d656630e-085c-5173-bad6-0ea25a668c0c
-- title:
--   Finite moment assembly from renewal step
-- statement:
--   From E[D 0]=1 and the one-step renewal E[D_{i+1}]=E[D_i]*a, assemble E[D_i]=a^i and the finite second-moment bound <=1+a.
-- source:
--   Assembly of 05+06 for 93e42cef; mesh linkage via 07.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_59.hex_31.Thm_Kyprianou_Ch06_WorkerC1_finiteSquareBoundTwoMulAdd
import Theorems.hex_e8.hex_78.Thm_Kyprianou_Ch06_WorkerC1_geometricTsumTwoMulAdd
import Theorems.hex_c9.hex_5e.Thm_Kyprianou_Ch06_WorkerC1_secondMomentFromRenewalBound
import Theorems.hex_39.hex_fb.Thm_Kyprianou_Ch06_WorkerC1_renewalExpectationPow
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.WorkerC1.finiteMomentAssemblyFromRenewalStep {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (D : Nat → Omega → Real) (a c : Real)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hc : c = 1 - a)
    (hD0 : ∀ i w, 0 ≤ D i w) (hD1 : ∀ i w, D i w ≤ 1)
    (hInt : ∀ i, Integrable (D i) P)
    (hE0 : (∫ w, D 0 w ∂P) = 1)
    (hstep : ∀ i, (∫ w, D (i + 1) w ∂P) = (∫ w, D i w ∂P) * a) (N : Nat) :
    (∫ w, ((c * ∑ i ∈ Finset.range N, D i w)^2) ∂P) ≤ 1 + a := by sorry
