-- Prove2me | Theorems.hex_93.hex_29.Thm_GlobalTheory_Amp_AbsConv_abs_core
-- name    : GlobalTheory.Amp.AbsConv.abs_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:06:32.665893+00:00
-- url     : https://prove2.me/theorems/93299de5-0f01-5a8e-a8c9-e57790e289e8
-- title:
--   Abs Conv: abs core
-- statement:
--   The Abs Conv construction uses the abs core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeAbsolutelyConvergentOperatorNormLe.lean#L159-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeAbsolutelyConvergentOperatorNormLe.lean#L159-L242

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselZhatInvAndRegularIffStatement
import Definitions.hex_8f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOperatorNormFinalArithmeticLeStatement
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationAbsoluteSidePieceBoundStatement
import Definitions.hex_b7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBoundByDyadicSummationStatement
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengthsStatement
import Definitions.hex_5d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivityStatement
import Definitions.hex_8a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPowStatement
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodularStatement
import Definitions.hex_cd.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableAndNormAmplitudeLeOfPairingsStatement
import Definitions.hex_e6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopMinorAndGramNumberLeMajorantLengthsStatement
import Definitions.hex_0c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberAndFibreSetsMeasurableStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeAbsolutelyConvergentOperatorNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.AbsConv
variable {k r : ℕ}

theorem GlobalTheory.Amp.AbsConv.abs_core : ∀ (k r : ℕ) {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (z z' : (Fin (2 * r + k + 1) → ℂ)) (π : Mat k r → (Wp →L[ℂ] Wp)) (π' : Mat k r → (Wq →L[ℂ] Wq)) (ψ ψ' : Mat k r → ℂ) (μG μW μW' νS νS' μR νR : Measure (Mt k r)) (Φ : Mat k r → Wp) (Φ' : Mat k r → Wq) (γ : Mat k r) (c κ s H₁ De : ℝ), 1 ≤ r → 2 * r + 6 ≤ k → 0 < κ → 0 < s → 1 ≤ H₁ → OneSide z π ψ μG μW (ENNReal.ofReal κ • lebN k r) νS Φ c → OneSide z' π' ψ' μG μW' (ENNReal.ofReal κ • lebN k r) νS' Φ' c → MomBd z νS Φ (24 * r ^ 3 + 1) H₁ → MomBd z' νS' Φ' (24 * r ^ 3 + 1) H₁ → TwoFl k r z z' γ → DeOK k r z z' γ De → NormR k r γ s μR → IsQuotMeas μG μR νR → Integrable (fun x => (innerSL ℂ (Φ' (Matrix.of x))).smulRight (Φ (γ * Matrix.of x))) νR ∧ ‖(haveI := FiniteDimensional.complete ℂ Wp; ampJ νR c Φ Φ' γ)‖ ≤ κ / s * absBd k r H₁ De (Dr k r z z' γ) := by sorry
