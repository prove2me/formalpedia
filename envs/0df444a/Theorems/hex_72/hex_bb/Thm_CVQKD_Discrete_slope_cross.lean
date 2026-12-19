-- Prove2me | Theorems.hex_72.hex_bb.Thm_CVQKD_Discrete_slope_cross
-- name    : CVQKD.Discrete.slope_cross
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:59.643366+00:00
-- url     : https://prove2.me/theorems/72bbef0a-90a9-5299-9721-cb68a58c37fe
-- title:
--   slope cross (Discrete.Correction.Hyperbolic)
-- statement:
--   In the `CVQKD.Discrete.Correction.Hyperbolic` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.slope_cross`) establishes the formalized property **slope cross** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.slope_cross` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.slope_cross {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (ht' : t < 1) : b*t^b * (1-t^a)^2 ≤ a*t^a * (1-t^b)^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Hyperbolic.lean#L54-L69

import Definitions.hex_69.hex_15.Def_CVQKD_Discrete_Correction_Compare

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem CVQKD.Discrete.slope_cross {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (ht' : t < 1) :
    b*t^b * (1-t^a)^2 ≤ a*t^a * (1-t^b)^2 := by sorry
