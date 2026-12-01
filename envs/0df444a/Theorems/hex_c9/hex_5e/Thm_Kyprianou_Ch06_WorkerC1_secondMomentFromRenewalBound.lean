-- Prove2me | Theorems.hex_c9.hex_5e.Thm_Kyprianou_Ch06_WorkerC1_secondMomentFromRenewalBound
-- name    : Kyprianou.Ch06.WorkerC1.secondMomentFromRenewalBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:03:48.802626+00:00
-- url     : https://prove2.me/theorems/c95e8b7e-ec6c-5d5a-9292-df6f5116a371
-- title:
--   Finite second-moment bound from renewal expectations
-- statement:
--   If 0<=D_i<=1 with E[D_i]=a^i and c=1-a, then the scaled finite partial sum satisfies E[(c sum_{range N} D)^2]<=1+a. Combines the finite (2i+1) pointwise bound with the geometric tsum closed form.
-- source:
--   Assembly step of hVN_bound in work_fix30.lean for 93e42cef: finite pointwise bound (finiteSquareBoundTwoMulAdd) plus expectation renewal plus geometric tsum (geometricTsumTwoMulAdd).

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.secondMomentFromRenewalBound {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (D : Nat → Omega → Real) (a c : Real) (ha0 : 0 ≤ a) (ha1 : a < 1) (hc : c = 1 - a) (hD0 : ∀ i w, 0 ≤ D i w) (hD1 : ∀ i w, D i w ≤ 1) (hInt : ∀ i, Integrable (D i) P) (hExp : ∀ i, (∫ w, D i w ∂P) = a ^ i) (N : Nat) : (∫ w, ((c * ∑ i ∈ Finset.range N, D i w)^2) ∂P) ≤ 1 + a := by sorry
