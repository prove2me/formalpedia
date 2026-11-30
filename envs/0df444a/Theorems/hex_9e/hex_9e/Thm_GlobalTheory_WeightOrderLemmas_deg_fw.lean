-- Prove2me | Theorems.hex_9e.hex_9e.Thm_GlobalTheory_WeightOrderLemmas_deg_fw
-- name    : GlobalTheory.WeightOrderLemmas.deg_fw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:22:26.172172+00:00
-- url     : https://prove2.me/theorems/9e9e896b-ef95-59ec-9463-498693646d3d
-- title:
--   Weight Order Lemmas: deg fw
-- statement:
--   The Weight Order Lemmas construction uses the deg fw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1846-L1871
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1846-L1871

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
variable {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.deg_fw (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (Lt Ix Dw.p Dw.q n) K) :
    RowDeg Dw.mult n K (fun τ i => a (τ, i)) (rename (fw Dw he) P) ↔ Deg Prod.fst (aa Dw pl a) P := by sorry
