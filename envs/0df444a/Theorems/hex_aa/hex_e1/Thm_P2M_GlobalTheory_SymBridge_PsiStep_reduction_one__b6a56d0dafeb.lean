-- Prove2me | Theorems.hex_aa.hex_e1.Thm_P2M_GlobalTheory_SymBridge_PsiStep_reduction_one__b6a56d0dafeb
-- name    : P2M_GlobalTheory_SymBridge_PsiStep_reduction_one__b6a56d0dafeb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:01:23.743572+00:00
-- url     : https://prove2.me/theorems/aae10268-cda2-5c11-8577-5690c199452a
-- title:
--   P2 M Global Theory Sym Bridge Psi Step reduction one  b6a56d0dafeb: P2 M Global Theory Sym Bridge Psi Step reduction one  b6a56d0dafeb
-- statement:
--   The P2 M Global Theory Sym Bridge Psi Step reduction one  b6a56d0dafeb construction uses the P2 M Global Theory Sym Bridge Psi Step reduction one  b6a56d0dafeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L40-L42

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrime
import Theorems.hex_1b.hex_00.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_reduction_one__3ef8d164658a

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
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem P2M_GlobalTheory_SymBridge_PsiStep_reduction_one__b6a56d0dafeb : redP P (1 : E) = 1 := by sorry

alias «GlobalTheory».«SymBridge».«PsiStep».«reduction_one'» := P2M_GlobalTheory_SymBridge_PsiStep_reduction_one__b6a56d0dafeb
