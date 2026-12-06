-- Prove2me | Theorems.hex_ba.hex_54.Thm_GlobalTheory_SymBridge_PsiStep_withCol_toLoc
-- name    : GlobalTheory.SymBridge.PsiStep.withCol_toLoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:56:35.463643+00:00
-- url     : https://prove2.me/theorems/ba54a263-886e-5ec2-9cf4-1cdf19d39d32
-- title:
--   Psi Step: with Col to Loc
-- statement:
--   The Psi Step construction uses the with Col to Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L102-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L102-L141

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

theorem GlobalTheory.SymBridge.PsiStep.withCol_toLoc {E k : Type} [Field E] [NumberField E] [StarRing E]
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k)
    {A B : Type} {n' n c' c : ℕ} (e : A ≃ Fin n) (e' : B ≃ Fin n') (hc' : c' = 0 + 1) (hc : c = 0)
    (x₀ : HomE E n' n) (y' : Sp E n) :
    withCol (toLoc ι e e' x₀) (fun a => ι (y' (e a))) =
      toLoc ι ((e.sumCongr (finCongr hc.symm)).trans finSumFinEquiv) ((e'.sumCongr (finCongr hc'.symm)).trans finSumFinEquiv)
        (joinCol (c' := c') (c := c) x₀ y') := by sorry
