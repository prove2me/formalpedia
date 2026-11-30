-- Prove2me | Theorems.hex_98.hex_33.Thm_GlobalTheory_QuotCutoff_continuous_mulM
-- name    : GlobalTheory.QuotCutoff.continuous_mulM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:34:37.646156+00:00
-- url     : https://prove2.me/theorems/98338272-0db2-4683-844d-512847a9e3e4
-- title:
--   Quot Cutoff: continuous mul M
-- statement:
--   The Quot Cutoff construction uses the continuous mul M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsNormalisedCutoff.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsNormalisedCutoff.lean#L17-L20

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_84.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPosStatement
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedCutoff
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
noncomputable section
open GlobalTheory
open GlobalTheory.QuotCutoff

theorem GlobalTheory.QuotCutoff.continuous_mulM {m : ℕ} : Continuous (fun p : PI.MtM m × PI.MtM m => mulM p.1 p.2) := by sorry
