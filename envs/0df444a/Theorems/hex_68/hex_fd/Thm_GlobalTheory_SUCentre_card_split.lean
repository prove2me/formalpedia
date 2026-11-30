-- Prove2me | Theorems.hex_68.hex_fd.Thm_GlobalTheory_SUCentre_card_split
-- name    : GlobalTheory.SUCentre.card_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:41:52.570541+00:00
-- url     : https://prove2.me/theorems/68fd36ee-6d58-5f88-97e8-74970773cad8
-- title:
--   SUCentre: card split
-- statement:
--   The SUCentre construction uses the card split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L28-L33

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_d7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraCentralAction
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
open GlobalTheory GlobalTheory.SUCentre

theorem GlobalTheory.SUCentre.card_split {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    ((univ.filter fun b => P b ∧ Q b).card : ℝ) + ((univ.filter fun b => P b ∧ ¬ Q b).card : ℝ) =
      ((univ.filter P).card : ℝ) := by sorry
