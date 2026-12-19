-- Prove2me | Theorems.hex_51.hex_fc.Thm_CVQKD_VirtualSymmetry_deFinettiCoefficient_pos
-- name    : CVQKD.VirtualSymmetry.deFinettiCoefficient_pos
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:43.492259+00:00
-- url     : https://prove2.me/theorems/51fc3cbc-c8b6-5599-8de0-586e2d493dcf
-- title:
--   de Finetti Coefficient pos (VirtualSymmetry.CutoffReduction)
-- statement:
--   In the `CVQKD.VirtualSymmetry.CutoffReduction` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.deFinettiCoefficient_pos`) establishes the formalized property **de Finetti Coefficient pos** within the virtual Gaussian symmetrization and canonical physical-transport comparisons framework.
--
--   Module context: Continuous-outcome virtual symmetry for physically cutoff-supported inputs. The only unproved analytic data are the explicit component certificates. Every optical, compression, integration, recovery, norm and controlled-record identity is discharged by the concrete checked maps. This is a reduction conditional on certificates, not the full security theorem.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 20 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.deFinettiCoefficient_pos` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.deFinettiCoefficient_pos (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) : 0 < deFinettiCoefficient n K η`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/CutoffReduction.lean#L21-L24

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d8.hex_b5.Def_CVQKD_Compat_QuantumInfoGauss
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
/-! Continuous-outcome virtual symmetry for physically cutoff-supported
inputs. The only unproved analytic data are the explicit component
certificates. Every optical, compression, integration, recovery, norm and
controlled-record identity is discharged by the concrete checked maps.
This is a reduction conditional on certificates, not the full security theorem. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Resolution CVQKD.Operator CVQKD.Invariant CVQKD.Heterodyne
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.VirtualSymmetry.deFinettiCoefficient_pos (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    0 < deFinettiCoefficient n K η := by sorry
