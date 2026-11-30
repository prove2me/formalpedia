-- Prove2me | Theorems.hex_56.hex_06.Thm_GlobalTheory_HaarInversion_measurable_invM
-- name    : GlobalTheory.HaarInversion.measurable_invM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:12:56.609047+00:00
-- url     : https://prove2.me/theorems/56066125-79e3-4114-aca7-d64fcbcf0022
-- title:
--   Haar Inversion: measurable inv M
-- statement:
--   The Haar Inversion construction uses the measurable inv M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LintegralInvEqOfBiInvariantMatGroup.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LintegralInvEqOfBiInvariantMatGroup.lean#L27-L34

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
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
open GlobalTheory GlobalTheory.HaarInversion

theorem GlobalTheory.HaarInversion.measurable_invM {m : ℕ} : Measurable (invM : PI.MtM m → PI.MtM m) := by sorry
