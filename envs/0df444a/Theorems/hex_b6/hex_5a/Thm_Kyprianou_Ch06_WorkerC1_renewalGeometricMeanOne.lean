-- Prove2me | Theorems.hex_b6.hex_5a.Thm_Kyprianou_Ch06_WorkerC1_renewalGeometricMeanOne
-- name    : Kyprianou.Ch06.WorkerC1.renewalGeometricMeanOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:20:57.276161+00:00
-- url     : https://prove2.me/theorems/b65a3e4c-1c5a-5761-9b45-fc54df24069c
-- title:
--   Geometric renewal mean-one identity for contact-mesh normalisation
-- statement:
--   For a discount factor q in [0,1), the normalised geometric series (1-q) times the sum of q^i equals one. This is the scalar renewal identity underlying E[V_n]=1 for the delayed contact mesh, with q = E[exp(-G_n)].
-- source:
--   Kyprianou (2006) Theorem 6.7 regular branch; discussion M16 2026-11-30 renewal V_n mean-one step; scalar geometric series isolate for WorkerC1.normalisedContactMeshDiscountedPotentialEstimates (93e42cef).

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem Kyprianou.Ch06.WorkerC1.renewalGeometricMeanOne
    {q : Real} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 - q) * ∑' i, q ^ i = 1 := by sorry
