-- Prove2me | Theorems.hex_74.hex_10.Thm_CVQKD_Purification_pureMarginal_eq_volumeDensityIntegral
-- name    : CVQKD.Purification.pureMarginal_eq_volumeDensityIntegral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:46.925461+00:00
-- url     : https://prove2.me/theorems/7410b38b-3590-54d6-831f-fa6da7554fd4
-- title:
--   pure Marginal eq volume Density Integral (Purification.PureMarginals)
-- statement:
--   In the `CVQKD.Purification.PureMarginals` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.pureMarginal_eq_volumeDensityIntegral`) establishes the formalized property **pure Marginal eq volume Density Integral** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   Module context: Full countable pure-state marginals and their exact optical resolution. All occupation indices are retained. The marginal is constructed by the existing positive density integral in ambient bounded operators.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 11 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.pureMarginal_eq_volumeDensityIntegral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.pureMarginal_eq_volumeDensityIntegral (ψ : EveSpace (Occupation M) E) : pureEveMarginal ψ = (Real.pi ^ Fintype.card M)⁻¹ • densityIntegral (fun α : Amplitudes M => rankOneHermitian (eveBra (opticalCoherent α) ψ)) volume`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PureMarginals.lean#L115-L126

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase

noncomputable section
/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals

theorem CVQKD.Purification.pureMarginal_eq_volumeDensityIntegral (ψ : EveSpace (Occupation M) E) :
    pureEveMarginal ψ = (Real.pi ^ Fintype.card M)⁻¹ •
      densityIntegral (fun α : Amplitudes M => rankOneHermitian (eveBra (opticalCoherent α) ψ))
        volume := by sorry
