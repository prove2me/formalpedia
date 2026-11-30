-- Prove2me | Theorems.hex_4b.hex_69.Thm_GlobalTheory_WeightOrderLemmas_cx_ne_cy
-- name    : GlobalTheory.WeightOrderLemmas.cx_ne_cy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:02.187066+00:00
-- url     : https://prove2.me/theorems/4b69b8f1-3064-5300-b63e-9d39896bba77
-- title:
--   Weight Order Lemmas: cx ne cy
-- statement:
--   The Weight Order Lemmas construction uses the cx ne cy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L717-L721
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L717-L721

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} {p q n : ℕ} (h : p + q ≤ n)
variable {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.cx_ne_cy (i : Fin p) (j : Fin q) : cy h j ≠ cx h i := by sorry
