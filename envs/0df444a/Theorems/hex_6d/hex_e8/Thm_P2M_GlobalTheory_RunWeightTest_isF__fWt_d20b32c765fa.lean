-- Prove2me | Theorems.hex_6d.hex_e8.Thm_P2M_GlobalTheory_RunWeightTest_isF__fWt_d20b32c765fa
-- name    : P2M_GlobalTheory_RunWeightTest_isF__fWt_d20b32c765fa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:19.822162+00:00
-- url     : https://prove2.me/theorems/6de8a79a-9e84-5873-af6b-0f0105743f4c
-- title:
--   P2 M Global Theory Run Weight Test is F  f Wt d20b32c765fa: P2 M Global Theory Run Weight Test is F  f Wt d20b32c765fa
-- statement:
--   The P2 M Global Theory Run Weight Test is F  f Wt d20b32c765fa construction uses the P2 M Global Theory Run Weight Test is F  f Wt d20b32c765fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EntriesOfGaps.lean#L103-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EntriesOfGaps.lean#L103-L142

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EntriesOfGaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunWeightTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons
variable {D : D7} {j : ℕ}
set_option autoImplicit false
variable {D : _root_.Formalism.BasicNotions.D7} {j : ℕ}

theorem P2M_GlobalTheory_RunWeightTest_isF__fWt_d20b32c765fa (ka : _root_.Formalism.MainNotions.WeightFamilies.Wt D j) (T nW nP : ℕ) (hW : Even nW)
    (hP : Even nP) :
    _root_.Formalism.MainNotions.WeightAlgebra.IsF' ka (_root_.Formalism.MainNotions.DIV.Cons.lWt D ka T nW hW) (_root_.Formalism.MainNotions.DIV.Cons.fWt D ka (_root_.Formalism.MainNotions.DIV.Cons.lWt D ka T nW hW) T nP hP) T nP := by sorry

alias «GlobalTheory».«RunWeightTest».«isF'_fWt» := P2M_GlobalTheory_RunWeightTest_isF__fWt_d20b32c765fa
