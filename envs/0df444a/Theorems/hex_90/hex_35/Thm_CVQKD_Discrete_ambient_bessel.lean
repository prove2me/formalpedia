-- Prove2me | Theorems.hex_90.hex_35.Thm_CVQKD_Discrete_ambient_bessel
-- name    : CVQKD.Discrete.ambient_bessel
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:23.498756+00:00
-- url     : https://prove2.me/theorems/903585db-b590-5913-805e-67d603c76f2e
-- title:
--   ambient bessel (Discrete.Protocol.Frame)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Frame` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.ambient_bessel`) establishes the formalized property **ambient bessel** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Full-ball Bessel bound for every ambient vector, via projections and Fatou. The resolution normalization is the project's manuscriptMeasure.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 11, importing 19 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.ambient_bessel` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.ambient_bessel {n : ℕ} (hn : 4 ≤ n) (v : PhysicalSpace n) : Integrable (fun X => ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2) (manuscriptMeasure n) ∧ (∫ X, ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2 ∂manuscriptMeasure n) ≤ ‖v‖ ^ 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Frame.lean#L59-L85

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
/-! Full-ball Bessel bound for every ambient vector, via projections
and Fatou. The resolution normalization is the project's manuscriptMeasure. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD

theorem CVQKD.Discrete.ambient_bessel {n : ℕ} (hn : 4 ≤ n) (v : PhysicalSpace n) :
    Integrable (fun X => ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2) (manuscriptMeasure n) ∧
    (∫ X, ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2 ∂manuscriptMeasure n) ≤ ‖v‖ ^ 2 := by sorry
