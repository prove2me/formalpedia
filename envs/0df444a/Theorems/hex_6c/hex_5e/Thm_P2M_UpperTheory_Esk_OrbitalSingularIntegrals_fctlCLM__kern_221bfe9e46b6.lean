-- Prove2me | Theorems.hex_6c.hex_5e.Thm_P2M_UpperTheory_Esk_OrbitalSingularIntegrals_fctlCLM__kern_221bfe9e46b6
-- name    : P2M_UpperTheory_Esk_OrbitalSingularIntegrals_fctlCLM__kern_221bfe9e46b6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:55:58.94226+00:00
-- url     : https://prove2.me/theorems/6c5e1ea0-bcb4-5480-890a-f04a906453b9
-- title:
--   P2 M Upper Theory Esk Orbital Singular Integrals fctl CLM  kern 221bfe9e46b6: P2 M Upper Theory Esk Orbital Singular Integrals fctl CLM  kern 221bfe9e46b6
-- statement:
--   The P2 M Upper Theory Esk Orbital Singular Integrals fctl CLM  kern 221bfe9e46b6 construction uses the P2 M Upper Theory Esk Orbital Singular Integrals fctl CLM  kern 221bfe9e46b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ContinuousCompTorusMap.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ContinuousCompTorusMap.lean#L115-L123

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_27.hex_f5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ContinuousCompTorusMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.OrbitalSingularIntegrals
open Complex Metric MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.Osgood
open scoped Real
variable {n : ℕ}

theorem P2M_UpperTheory_Esk_OrbitalSingularIntegrals_fctlCLM__kern_221bfe9e46b6 {c z : Fin n → ℂ} {r : ℝ} (hr : 0 < r) {f : (Fin n → ℂ) → ℂ}
    (hf : SepHol f (closedBall c r)) (hz : z ∈ ball c r) :
    fctlCLM' c r f (continuous_comp_torusMap' hr.le hf.1) (kern c r z) = (2 * π * I) ^ n * f z := by sorry

alias «UpperTheory».«Esk».«OrbitalSingularIntegrals».«fctlCLM'_kern» := P2M_UpperTheory_Esk_OrbitalSingularIntegrals_fctlCLM__kern_221bfe9e46b6
