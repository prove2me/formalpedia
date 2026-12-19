-- Prove2me | Theorems.hex_63.hex_56.Thm_CVQKD_Parallel_Extraction_whitened_collision_le
-- name    : CVQKD.Parallel.Extraction.whitened_collision_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:01.37913+00:00
-- url     : https://prove2.me/theorems/6356a60d-6b4f-58c7-a6f9-23c0b63634c8
-- title:
--   whitened collision le (Parallel.Extraction.Whitening)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Whitening` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.whitened_collision_le`) establishes the following result: Domination of each whitened block controls its collision diagonal.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 2 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.whitened_collision_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.whitened_collision_le (S : Matrix I I ℂ) (B : HermitianMat I ℂ) (hB : 0 ≤ B) (hBS : B.mat ≤ CFC.sqrt S) : ‖B‖ ^ 2 ≤ (fourthRoot S * B.mat * fourthRoot S).trace.re`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Whitening.lean#L64-L76

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening

noncomputable section
/-! Finite singularity-safe whitening and the weighted Schatten estimate.
There are no inverses in this construction. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem CVQKD.Parallel.Extraction.whitened_collision_le (S : Matrix I I ℂ) (B : HermitianMat I ℂ)
    (hB : 0 ≤ B) (hBS : B.mat ≤ CFC.sqrt S) :
    ‖B‖ ^ 2 ≤ (fourthRoot S * B.mat * fourthRoot S).trace.re := by sorry
