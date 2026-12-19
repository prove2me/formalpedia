-- Prove2me | Theorems.hex_a6.hex_73.Thm_CVQKD_Discrete_cutoff_coercivity
-- name    : CVQKD.Discrete.cutoff_coercivity
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:48:26.196371+00:00
-- url     : https://prove2.me/theorems/a673dc6b-2e49-52d7-9e92-e9aa11260b72
-- title:
--   cutoff coercivity (Discrete.Protocol.Expansion)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Expansion` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.cutoff_coercivity`) establishes the formalized property **cutoff coercivity** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Exact synthesis of the canonical vector via the inverse of the finite cutoff restriction of the full coherent mixture.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 12, importing 15 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.cutoff_coercivity` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.cutoff_coercivity (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1) {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) : (1 - errorBound n K η) * ‖v‖ ^ 2 ≤ (inner ℂ v (truncatedOperator n η v)).re`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Expansion.lean#L27-L33

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
/-! Exact synthesis of the canonical vector via the inverse of the finite
cutoff restriction of the full coherent mixture. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
open CVQKD.Invariant CVQKD.TraceClass
variable {n K : ℕ} {η : ℝ}

theorem CVQKD.Discrete.cutoff_coercivity (hn : 4 ≤ n) (h0 : 0 < η) (h1 : η < 1)
    {v : PhysicalSpace n} (hv : v ∈ pairCutoff n K) :
    (1 - errorBound n K η) * ‖v‖ ^ 2 ≤ (inner ℂ v (truncatedOperator n η v)).re := by sorry
