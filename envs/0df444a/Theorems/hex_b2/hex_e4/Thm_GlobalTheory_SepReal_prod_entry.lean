-- Prove2me | Theorems.hex_b2.hex_e4.Thm_GlobalTheory_SepReal_prod_entry
-- name    : GlobalTheory.SepReal.prod_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:50:40.935246+00:00
-- url     : https://prove2.me/theorems/b2e43928-c083-5596-8fa8-fa0449652142
-- title:
--   Sep Real: prod entry
-- statement:
--   The Sep Real construction uses the prod entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/OneMemNbh.lean#L172-L175

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem GlobalTheory.SepReal.prod_entry (l : List (Mat 1)) : l.prod 0 0 = (l.map fun X => X 0 0).prod := by sorry
