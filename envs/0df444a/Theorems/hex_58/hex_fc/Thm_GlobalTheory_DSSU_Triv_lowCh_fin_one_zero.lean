-- Prove2me | Theorems.hex_58.hex_fc.Thm_GlobalTheory_DSSU_Triv_lowCh_fin_one_zero
-- name    : GlobalTheory.DSSU.Triv.lowCh_fin_one_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:42:55.242317+00:00
-- url     : https://prove2.me/theorems/58fc3258-b875-58fa-a661-1fe41c1cc3e4
-- title:
--   Triv: low Ch fin one zero
-- statement:
--   The Triv construction uses the low Ch fin one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassificationRankOne.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassificationRankOne.lean#L54-L55

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_7e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationRankOne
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
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.Triv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.DSSU.Triv.lowCh_fin_one_zero (ε : Fin 1 → Bool) : lowCh ε 0 = 0 := by sorry
