-- Prove2me | Theorems.hex_b8.hex_42.Thm_GlobalTheory_CentralChar_inv_facts
-- name    : GlobalTheory.CentralChar.inv_facts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:23:58.72348+00:00
-- url     : https://prove2.me/theorems/b842da49-a4b9-5001-9ff7-aa388d07b526
-- title:
--   Central Char: inv facts
-- statement:
--   The Central Char construction uses the inv facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmulOneMem.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmulOneMem.lean#L23-L36

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CentralChar
variable {n : ℕ}

theorem GlobalTheory.CentralChar.inv_facts (ε : Fin n → Bool) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) :
    (Jm ε * gᴴ * Jm ε) * g = 1 ∧ g * (Jm ε * gᴴ * Jm ε) = 1 ∧ (Jm ε * gᴴ * Jm ε) ∈ UJset ε := by sorry
