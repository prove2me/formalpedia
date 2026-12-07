-- Prove2me | Theorems.hex_da.hex_d1.Thm_GlobalTheory_bpNear_gapAtLeast
-- name    : GlobalTheory.bpNear_gapAtLeast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:54:25.648927+00:00
-- url     : https://prove2.me/theorems/dad114f8-16ef-5d9b-9fbf-e834333d8a93
-- title:
--   Global Theory: bp Near gap At Least
-- statement:
--   The Global Theory construction uses the bp Near gap At Least property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BpFormsOfThmBpDS.lean#L110-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BpFormsOfThmBpDS.lean#L110-L122

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenGapCoefStatement
import Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLocalSectionBoundsStatement
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBesselScaleBoundStatement
import Definitions.hex_4e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpqRepVocabularyAgree
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BpFormsOfThmBpDS
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants GlobalTheory.ThA
open GlobalTheory

theorem GlobalTheory.bpNear_gapAtLeast {n : ℕ} (ε : Fin n → Bool) (lam lam0 : Fin n → ℝ) (h : ℝ) (h0 : GapAtLeast ε lam0 h)
    (hg : AllGaps lam0 (200 * l1 lam lam0)) : GapAtLeast ε lam (h / 2) := by sorry
