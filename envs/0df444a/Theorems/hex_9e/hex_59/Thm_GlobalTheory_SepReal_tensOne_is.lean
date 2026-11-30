-- Prove2me | Theorems.hex_9e.hex_59.Thm_GlobalTheory_SepReal_tensOne_is
-- name    : GlobalTheory.SepReal.tensOne_is
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:59:10.764134+00:00
-- url     : https://prove2.me/theorems/9e59f9a7-5ea6-5966-940a-335014821737
-- title:
--   Sep Real: tens One is
-- statement:
--   The Sep Real construction uses the tens One is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L208-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L208-L235

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
attribute [instance] TensDat.nK TensDat.iK
open scoped ContDiff
open GlobalTheory.Survey.MatrixExponentialEntries (chi)

theorem GlobalTheory.SepReal.tensOne_is (ε : Fin 1 → Bool) (m : ℤ) : (tensOne ε m).Is ε (fun _ => (m : ℝ)) (chi m) := by sorry
