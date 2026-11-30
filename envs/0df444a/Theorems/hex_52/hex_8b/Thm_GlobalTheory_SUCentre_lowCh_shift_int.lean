-- Prove2me | Theorems.hex_52.hex_8b.Thm_GlobalTheory_SUCentre_lowCh_shift_int
-- name    : GlobalTheory.SUCentre.lowCh_shift_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:41:52.921433+00:00
-- url     : https://prove2.me/theorems/528bc840-e609-5546-ac45-22efb0ff3788
-- title:
--   SUCentre: low Ch shift int
-- statement:
--   The SUCentre construction uses the low Ch shift int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L35-L53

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

theorem GlobalTheory.SUCentre.lowCh_shift_int {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) (hlam : IsParU lam) (c : ℝ) (a : Fin n) :
    ∃ k : ℤ, lowCh ε (fun b => lam b - c) a = (k : ℝ) - c := by sorry
