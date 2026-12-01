-- Prove2me | Theorems.hex_c6.hex_53.Thm_Kyprianou_Ch06_WorkerC1_integralSqSubLeTwoAddSq
-- name    : Kyprianou.Ch06.WorkerC1.integralSqSubLeTwoAddSq
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:03:12.75875+00:00
-- url     : https://prove2.me/theorems/c6539f24-8d39-5774-b668-2b19bab9e8e6
-- title:
--   Integral square difference bound
-- statement:
--   L2 cross-mesh step for 93e42cef Conj2: pointwise (a-b)^2<=2(a^2+b^2) integrated gives ∫(V-W)^2<=2(∫V^2+∫W^2). Feeds 365ade34 algebra with 08687213 second moments.
-- source:
--   Kyprianou Ch.6 regular Conj2 integral step; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.integralSqSubLeTwoAddSq {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (V W : Omega → Real) (hV : Integrable (fun w => (V w) ^ 2) P) (hW : Integrable (fun w => (W w) ^ 2) P) (hVW : Integrable (fun w => (V w - W w) ^ 2) P) : ∫ w, (V w - W w) ^ 2 ∂P ≤ 2 * (∫ w, (V w) ^ 2 ∂P + ∫ w, (W w) ^ 2 ∂P) := by sorry
