-- Prove2me | Theorems.hex_b7.hex_89.Thm_GlobalTheory_QuotWeil_measurable_invM
-- name    : GlobalTheory.QuotWeil.measurable_invM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:32:29.226612+00:00
-- url     : https://prove2.me/theorems/b789a382-9066-5050-861e-7be86a8762d4
-- title:
--   Quot Weil: measurable inv M
-- statement:
--   The Quot Weil construction uses the measurable inv M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsQuotientMeasureWeil.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsQuotientMeasureWeil.lean#L23-L29

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_4d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroupStatement
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoffStatement
import Definitions.hex_5a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsQuotientMeasureWeil
import Theorems.hex_56.hex_06.Thm_GlobalTheory_HaarInversion_measurable_invM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.QuotWeil

theorem GlobalTheory.QuotWeil.measurable_invM {m : ℕ} :
    Measurable (fun s : PI.MtM m => (fun i j => (Matrix.of s)⁻¹ i j : PI.MtM m)) := by sorry
