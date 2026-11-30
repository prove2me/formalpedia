-- Prove2me | Theorems.hex_74.hex_19.Thm_UpperTheory_Esk_AnnihilatorQuotientResidues_lint_eq
-- name    : UpperTheory.Esk.AnnihilatorQuotientResidues.lint_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:10.806889+00:00
-- url     : https://prove2.me/theorems/7419fbc9-c7c1-4d2f-94df-d400c0a1bb80
-- title:
--   Annihilator Quotient Residues: lint eq
-- statement:
--   The Annihilator Quotient Residues construction uses the lint eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionIntegralSwapProof.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionIntegralSwapProof.lean#L49-L56

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e2.hex_98.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ActionIntegralSwapProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.AnnihilatorQuotientResidues
variable {G Y : Type} [Group G] [MeasurableSpace Y] [MulAction G Y] {μ : Measure Y}

theorem UpperTheory.Esk.AnnihilatorQuotientResidues.lint_eq [Countable G] (hP : Pres G μ) {b b' : Y → ℝ} (hb : IsCut G b) (hb' : IsCut G b')
    (u : Y → ℝ≥0∞) (hu : Measurable u) (hinv : ∀ (g : G) y, u (g • y) = u y) :
    ∫⁻ y, ENNReal.ofReal (b y) * u y ∂μ = ∫⁻ y, ENNReal.ofReal (b' y) * u y ∂μ := by sorry
