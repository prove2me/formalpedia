-- Prove2me | Theorems.hex_7b.hex_9f.Thm_CVQKD_TraceClass_HermitianTC_ofMatrix_traceNorm
-- name    : CVQKD.TraceClass.HermitianTC.ofMatrix_traceNorm
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:09.459004+00:00
-- url     : https://prove2.me/theorems/7b9fe334-cf4f-53b1-a581-9112f5217a6c
-- title:
--   of Matrix trace Norm (TraceClass.TraceNormFinite)
-- statement:
--   In the `CVQKD.TraceClass.TraceNormFinite` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.ofMatrix_traceNorm`) establishes the following result: Exact equality with the established finite trace norm, not equivalence up to a dimension constant or a replacement by a Hilbert-Schmidt norm.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.ofMatrix_traceNorm` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.ofMatrix_traceNorm (M : HermitianMat I ℂ) : traceNorm (ofMatrix M) = M.mat.traceNorm`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormFinite.lean#L87-L97

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section
/-! Exact agreement between the new Hermitian trace norm and the established
unhalved matrix trace norm. The upper bound uses the existing finite spectral
positive/negative decomposition; the lower bound tests every positive
decomposition of the actual operator. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem CVQKD.TraceClass.HermitianTC.ofMatrix_traceNorm (M : HermitianMat I ℂ) : traceNorm (ofMatrix M) = M.mat.traceNorm := by sorry
