-- Prove2me | Theorems.hex_63.hex_67.Thm_CVQKD_Operator_finiteEnergyOperatorDomination
-- name    : CVQKD.Operator.finiteEnergyOperatorDomination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:29.987323+00:00
-- url     : https://prove2.me/theorems/63674829-8806-5e9e-a53c-64784166d169
-- title:
--   finite Energy Operator Domination (Operator.FiniteEnergy)
-- statement:
--   In the `CVQKD.Operator.FiniteEnergy` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.finiteEnergyOperatorDomination`) establishes the following result: Ambient Loewner order and unrestricted all-vector integral inequality. No positivity assumption on 1-errorBound and no extra sector-count factor.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 11, importing 14 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.finiteEnergyOperatorDomination` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.finiteEnergyOperatorDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : (1 - errorBound n K η) • pairCutoffProjection n K ≤ truncatedOperator n η ∧ ∀ h : PhysicalSpace n, Integrable (fun A => ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2) (truncatedMeasure n η) ∧ (1 - errorBound n K η) * ‖pairCutoffProjection n K h‖ ^ 2 ≤ ∫ A, ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2 ∂tr...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/FiniteEnergy.lean#L66-L82

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
/-! Unconditional finite-energy domination for the actual pair cutoff and the
FULL normalized coherent family. Every radial, projected-resolution, trace and
truncated-block premise is discharged by the imported proved results. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.finiteEnergyOperatorDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    (1 - errorBound n K η) • pairCutoffProjection n K ≤ truncatedOperator n η ∧
    ∀ h : PhysicalSpace n,
      Integrable (fun A => ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2)
        (truncatedMeasure n η) ∧
      (1 - errorBound n K η) * ‖pairCutoffProjection n K h‖ ^ 2 ≤
        ∫ A, ‖inner ℂ (normalizedCoherent n A) h‖ ^ 2 ∂truncatedMeasure n η := by sorry
