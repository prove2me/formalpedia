-- Prove2me | Theorems.hex_a0.hex_84.Thm_CVQKD_Discrete_sandwich_words
-- name    : CVQKD.Discrete.sandwich_words
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:17.234244+00:00
-- url     : https://prove2.me/theorems/a08483de-f765-5b65-b82d-be2ea320fbc3
-- title:
--   sandwich words (Discrete.Contracted.Reference)
-- statement:
--   In the `CVQKD.Discrete.Contracted.Reference` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.sandwich_words`) establishes the formalized property **sandwich words** within the radial-copy contraction operators, radial budgets, and contracted trace-distance bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 8 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.sandwich_words` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.sandwich_words (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1) {ρ : HermitianTC H} (hp : Positive ρ) (ht : realTrace ρ = 1) {c : ℝ} (hc : 0 ≤ c) (w : J → H) (h : (∑ j, rankOne ℂ (w j) (w j)) ≤ c • operator ρ) : (∑ j, rankOne ℂ (B (w j)) (B (w j))) ≤ c • operator (completeReference B ρ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Contracted/Reference.lean#L45-L55

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_d6.hex_a9.Def_CVQKD_Discrete_Contracted_Reference
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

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

theorem CVQKD.Discrete.sandwich_words (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1) {ρ : HermitianTC H}
    (hp : Positive ρ) (ht : realTrace ρ = 1) {c : ℝ} (hc : 0 ≤ c)
    (w : J → H) (h : (∑ j, rankOne ℂ (w j) (w j)) ≤ c • operator ρ) :
    (∑ j, rankOne ℂ (B (w j)) (B (w j))) ≤ c • operator (completeReference B ρ) := by sorry
