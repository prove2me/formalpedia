-- Prove2me | Theorems.hex_77.hex_74.Thm_GlobalTheory_RealInd_Stages_restr_of_not_mem
-- name    : GlobalTheory.RealInd.Stages.restr_of_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:56:44.013537+00:00
-- url     : https://prove2.me/theorems/7774393b-e9a5-5323-a675-3b0d26120fd4
-- title:
--   Stages: restr of not mem
-- statement:
--   The Stages construction uses the restr of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrOfNotMem.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrOfNotMem.lean#L30-L31

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL GlobalTheory.FlagMeas GlobalTheory.RealInd
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages
variable {n a b : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.RealInd.Stages.restr_of_not_mem {U : Type} [Zero U] {M : Subgroup (UJ ε)} (F : UJ ε → U) (g : UJ ε) {m : UJ ε}
    (hm : m ∉ M) : restr M F g m = 0 := by sorry
