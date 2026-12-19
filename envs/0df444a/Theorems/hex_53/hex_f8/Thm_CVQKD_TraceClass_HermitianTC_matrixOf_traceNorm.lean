-- Prove2me | Theorems.hex_53.hex_f8.Thm_CVQKD_TraceClass_HermitianTC_matrixOf_traceNorm
-- name    : CVQKD.TraceClass.HermitianTC.matrixOf_traceNorm
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:27.128488+00:00
-- url     : https://prove2.me/theorems/53f889ab-9bd5-5a72-8ead-68de35af5bef
-- title:
--   matrix Of trace Norm (TraceClass.TraceNormFinite)
-- statement:
--   In the `CVQKD.TraceClass.TraceNormFinite` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.matrixOf_traceNorm`) establishes the formalized property **matrix Of trace Norm** within the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges framework.
--
--   Module context: Exact agreement between the new Hermitian trace norm and the established unhalved matrix trace norm. The upper bound uses the existing finite spectral positive/negative decomposition; the lower bound tests every positive decomposition of the actual operator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.matrixOf_traceNorm` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.matrixOf_traceNorm (T : HermitianTC (EuclideanSpace ℂ I)) : (matrixOf T).traceNorm = ‖T‖`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormFinite.lean#L99-L103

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

theorem CVQKD.TraceClass.HermitianTC.matrixOf_traceNorm (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).traceNorm = ‖T‖ := by sorry
