-- Prove2me | Theorems.hex_7c.hex_47.Thm_CVQKD_Parallel_Extraction_compression_domination
-- name    : CVQKD.Parallel.Extraction.compression_domination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:02.705123+00:00
-- url     : https://prove2.me/theorems/7c4799ef-02b3-57ec-975d-9e2b72f55977
-- title:
--   compression domination (Parallel.Extraction.Compression)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Compression` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.compression_domination`) establishes the following result: Positivity and domination survive the very same compression.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.compression_domination` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.compression_domination {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E) {T S : HermitianTC E} (h : Positive (S - T)) : Positive (sandwichMap U.toContinuousLinearMap.adjoint S - sandwichMap U.toContinuousLinearMap.adjoint T)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Compression.lean#L114-L120

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section
/-! Common finite compressions in the genuine trace norm. Limits are taken
at already-existing operators; no completeness of HermitianTC is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem CVQKD.Parallel.Extraction.compression_domination {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E)
    {T S : HermitianTC E} (h : Positive (S - T)) :
    Positive (sandwichMap U.toContinuousLinearMap.adjoint S -
      sandwichMap U.toContinuousLinearMap.adjoint T) := by sorry
