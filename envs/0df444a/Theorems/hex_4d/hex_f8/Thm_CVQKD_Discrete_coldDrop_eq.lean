-- Prove2me | Theorems.hex_4d.hex_f8.Thm_CVQKD_Discrete_coldDrop_eq
-- name    : CVQKD.Discrete.coldDrop_eq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:41.277606+00:00
-- url     : https://prove2.me/theorems/4df823da-ed6e-5370-8c03-c066232b6f0f
-- title:
--   cold Drop eq (Discrete.Correction.Correction)
-- statement:
--   In the `CVQKD.Discrete.Correction.Correction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.coldDrop_eq`) establishes the formalized property **cold Drop eq** within the enclosing-interval endpoint bounds converting interval tests into exact covariance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.coldDrop_eq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.coldDrop_eq {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) : let r := geometricRatio t x coldDrop t x = t*(1-r)/((1-t)*(1-t*r))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Correction.lean#L53-L65

import Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

theorem CVQKD.Discrete.coldDrop_eq {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) :
    let r := geometricRatio t x
    coldDrop t x = t*(1-r)/((1-t)*(1-t*r)) := by sorry
