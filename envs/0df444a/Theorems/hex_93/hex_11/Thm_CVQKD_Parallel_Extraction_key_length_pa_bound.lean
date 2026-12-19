-- Prove2me | Theorems.hex_93.hex_11.Thm_CVQKD_Parallel_Extraction_key_length_pa_bound
-- name    : CVQKD.Parallel.Extraction.key_length_pa_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:05.352315+00:00
-- url     : https://prove2.me/theorems/9311666a-db80-5788-807e-75929f5afc62
-- title:
--   key length pa bound (Parallel.Extraction.Composition)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Composition` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.key_length_pa_bound`) establishes the following result: The literal key condition gives εPA/2, before the manuscript relaxes it.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.key_length_pa_bound` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.key_length_pa_bound (ell m rver : ℕ) (A L εPA : ℝ) (hA : 0 < A) (hL : 0 < L) (hε : 0 < εPA) (hlen : (ell : ℝ) ≤ Real.logb 2 L - Real.logb 2 A - (m : ℝ) - (rver : ℝ) - 2 * Real.logb 2 (1 / εPA)) : (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L)) ≤ εPA / 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Composition.lean#L82-L90

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
/-! Approximation, removed-positive-branch cost, and conditional extraction.
No statement here establishes the pre-hashing premises for reconciliation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Parallel.Extraction.key_length_pa_bound (ell m rver : ℕ) (A L εPA : ℝ)
    (hA : 0 < A) (hL : 0 < L) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ Real.logb 2 L - Real.logb 2 A - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * (A * (2 : ℝ) ^ (m + rver) / L)) ≤ εPA / 2 := by sorry
