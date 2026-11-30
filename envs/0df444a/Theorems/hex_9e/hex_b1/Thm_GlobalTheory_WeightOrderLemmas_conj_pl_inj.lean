-- Prove2me | Theorems.hex_9e.hex_b1.Thm_GlobalTheory_WeightOrderLemmas_conj_pl_inj
-- name    : GlobalTheory.WeightOrderLemmas.conj_pl_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:41:32.461136+00:00
-- url     : https://prove2.me/theorems/9eb18394-faa1-4553-9cb0-067576941e0c
-- title:
--   Weight Order Lemmas: conj pl inj
-- statement:
--   The Weight Order Lemmas construction uses the conj pl inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1726-L1727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1726-L1727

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
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
include he

theorem GlobalTheory.WeightOrderLemmas.conj_pl_inj {s t : Ix} (e : ComplexEmbedding.conjugate (pl s) = ComplexEmbedding.conjugate (pl t)) : s = t := by sorry
