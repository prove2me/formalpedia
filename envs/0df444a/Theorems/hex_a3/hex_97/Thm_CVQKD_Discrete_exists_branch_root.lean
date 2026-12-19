-- Prove2me | Theorems.hex_a3.hex_97.Thm_CVQKD_Discrete_exists_branch_root
-- name    : CVQKD.Discrete.exists_branch_root
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:59.167422+00:00
-- url     : https://prove2.me/theorems/a397d465-281e-5447-8adf-c220f2f73de8
-- title:
--   exists branch root (Discrete.Recovery.BranchForm)
-- statement:
--   In the `CVQKD.Discrete.Recovery.BranchForm` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.exists_branch_root`) establishes the following result: A positive trace functional dominated by the input trace on pure states has a bounded Hilbert-space square root, also in infinite dimension.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 11 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.exists_branch_root` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.exists_branch_root (φ : TC H →ₗ[ℂ] ℂ) (hr : ∀ z, (φ (rankOneTC z z)).im = 0) (hp : ∀ z, 0 ≤ (φ (rankOneTC z z)).re) (hu : ∀ z, (φ (rankOneTC z z)).re ≤ ‖z‖ ^ 2) : ∃ R : H →L[ℂ] H, ∀ z, ‖R z‖ ^ 2 = (φ (rankOneTC z z)).re`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/BranchForm.lean#L84-L100

import Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery

noncomputable section
/-! Quadratic realization of the probability of a recovery branch. The
operator constructed here only represents its trace. The state-valued
output is still the actual channel block. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.Discrete.exists_branch_root (φ : TC H →ₗ[ℂ] ℂ)
    (hr : ∀ z, (φ (rankOneTC z z)).im = 0) (hp : ∀ z, 0 ≤ (φ (rankOneTC z z)).re)
    (hu : ∀ z, (φ (rankOneTC z z)).re ≤ ‖z‖ ^ 2) :
    ∃ R : H →L[ℂ] H, ∀ z, ‖R z‖ ^ 2 = (φ (rankOneTC z z)).re := by sorry
