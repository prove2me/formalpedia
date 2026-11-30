-- Prove2me | Theorems.hex_8c.hex_a5.Thm_GlobalTheory_Amp_DegConv_cochainExtendByZeroSubgroup_of_mem
-- name    : GlobalTheory.Amp.DegConv.cochainExtendByZeroSubgroup_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:10:30.589137+00:00
-- url     : https://prove2.me/theorems/8ca528b0-b814-53a2-8a99-73f2e96bc4ea
-- title:
--   Deg Conv: cochain Extend By Zero Subgroup of mem
-- statement:
--   The Deg Conv construction uses the cochain Extend By Zero Subgroup of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeDegenerateOperatorNormLeRealPlace.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeDegenerateOperatorNormLeRealPlace.lean#L60-L61

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_6b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DyadicSummationWithDecayStatement
import Definitions.hex_15.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberMulLeadingMinorLeTwoPowStatement
import Definitions.hex_9b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymmStatement
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuousStatement
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplificationDegenerateSidePieceBoundStatement
import Definitions.hex_7e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsGramNumberLeMajorantLengthsStatement
import Definitions.hex_59.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagGramNumberNormalizedIndicatorStatement
import Definitions.hex_cd.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableAndNormAmplitudeLeOfPairingsStatement
import Definitions.hex_a2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeDegenerateOperatorNormLeRealPlace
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.DegConv
variable {k r : ℕ}

theorem GlobalTheory.Amp.DegConv.cochainExtendByZeroSubgroup_of_mem (f : Mat k r → ℝ) {x : Mt k r} (hx : Matrix.of x ∈ GG k r) : ext0 f x = f (Matrix.of x) := by sorry
