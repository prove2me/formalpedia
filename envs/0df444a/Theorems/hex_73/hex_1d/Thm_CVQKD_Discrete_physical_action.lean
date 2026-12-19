-- Prove2me | Theorems.hex_73.hex_1d.Thm_CVQKD_Discrete_physical_action
-- name    : CVQKD.Discrete.physical_action
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:44:58.317483+00:00
-- url     : https://prove2.me/theorems/731d6296-f2dc-58fd-9603-999668d5bfc4
-- title:
--   physical action (Discrete.Radial.Transport)
-- statement:
--   In the `CVQKD.Discrete.Radial.Transport` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.physical_action`) establishes the formalized property **physical action** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 11 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.physical_action` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.physical_action (n : ℕ) (U : ModeUnitary n) (v : PhysicalSpace n) : physicalEveEquiv n (passiveAction n U v) = eveABAction n U (fiberMap _ (referenceAction n U : CanonicalCopy n →L[ℂ] CanonicalCopy n) (physicalEveEquiv n v))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Transport.lean#L67-L96

import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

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
open scoped TensorProduct

theorem CVQKD.Discrete.physical_action (n : ℕ) (U : ModeUnitary n) (v : PhysicalSpace n) :
    physicalEveEquiv n (passiveAction n U v) =
      eveABAction n U (fiberMap _ (referenceAction n U : CanonicalCopy n →L[ℂ] CanonicalCopy n)
        (physicalEveEquiv n v)) := by sorry
