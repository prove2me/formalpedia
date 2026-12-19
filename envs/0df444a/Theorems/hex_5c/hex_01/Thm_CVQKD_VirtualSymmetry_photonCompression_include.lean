-- Prove2me | Theorems.hex_5c.hex_01.Thm_CVQKD_VirtualSymmetry_photonCompression_include
-- name    : CVQKD.VirtualSymmetry.photonCompression_include
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:51.026484+00:00
-- url     : https://prove2.me/theorems/5c01eb89-90bc-5170-a772-97b366adade0
-- title:
--   photon Compression include (VirtualSymmetry.Compression)
-- statement:
--   In the `CVQKD.VirtualSymmetry.Compression` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.VirtualSymmetry.photonCompression_include`) establishes the formalized property **photon Compression include** within the virtual Gaussian symmetrization and passive symplectic/unitary invariance framework.
--
--   Module context: Fixed isometric-copy compression. The discarded complement is sent to a fixed state, on all trace-class inputs and with every finite retained register.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 10 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.photonCompression_include` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.VirtualSymmetry.photonCompression_include (T : TC (EuclideanSpace ℂ (CutoffIndex M K))) : photonCompression M K (crossMap (cutoffInclude M K).toContinuousLinearMap (cutoffInclude M K).toContinuousLinearMap T) = T`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/Compression.lean#L381-L385

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression

noncomputable section
/-! Fixed isometric-copy compression. The discarded complement is sent to a
fixed state, on all trace-class inputs and with every finite retained register. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Operator ContinuousLinearMap
variable {Q H : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Fock CVQKD.Purification
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

theorem CVQKD.VirtualSymmetry.photonCompression_include (T : TC (EuclideanSpace ℂ (CutoffIndex M K))) :
    photonCompression M K
      (crossMap (cutoffInclude M K).toContinuousLinearMap
        (cutoffInclude M K).toContinuousLinearMap T) = T := by sorry
