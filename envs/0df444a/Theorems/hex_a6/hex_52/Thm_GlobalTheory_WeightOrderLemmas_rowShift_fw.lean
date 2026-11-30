-- Prove2me | Theorems.hex_a6.hex_52.Thm_GlobalTheory_WeightOrderLemmas_rowShift_fw
-- name    : GlobalTheory.WeightOrderLemmas.rowShift_fw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:22.84135+00:00
-- url     : https://prove2.me/theorems/a652af44-7038-58d8-837b-6788a521bf53
-- title:
--   Weight Order Lemmas: row Shift fw
-- statement:
--   The Weight Order Lemmas construction uses the row Shift fw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1810-L1824
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1810-L1824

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

theorem GlobalTheory.WeightOrderLemmas.rowShift_fw {ρ ρ' : Row Ix Dw.p Dw.q} {σ : E →+* ℂ} {i i' : Fin (Dw.mult σ)}
    (h1 : ∀ b : Fin n, fw Dw he (ρ, b) = ⟨σ, i, b⟩) (h2 : ∀ b : Fin n, fw Dw he (ρ', b) = ⟨σ, i', b⟩) (c : K)
    (P : MvPolynomial (Lt Ix Dw.p Dw.q n) K) :
    rowShift Dw.mult n K σ i i' c (rename (fw Dw he) P) = rename (fw Dw he) (shift ρ ρ' c P) := by sorry
