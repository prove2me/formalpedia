-- Prove2me | Theorems.hex_d0.hex_72.Thm_GlobalTheory_SymBridge_PsiStep_joinCol_apply
-- name    : GlobalTheory.SymBridge.PsiStep.joinCol_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:21:22.797265+00:00
-- url     : https://prove2.me/theorems/d0723c4f-66d4-5a1f-8b56-bf5fc036a11e
-- title:
--   Psi Step: join Col apply
-- statement:
--   The Psi Step construction uses the join Col apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L84-L88

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.PsiStep
variable {E : Type} [Field E]

theorem GlobalTheory.SymBridge.PsiStep.joinCol_apply {n' c' n c : ℕ} (x₀ : HomE E n' n) (y' : Sp E n) (v : Fin (n' + c') → E) (i : Fin n) :
    joinCol (c' := c') (c := c) x₀ y' v (Fin.castAdd c i) =
      x₀ (fun l => v (Fin.castAdd c' l)) i + atNL E (n' + c') n' v * y' i := by sorry
