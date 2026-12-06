-- Prove2me | Theorems.hex_4c.hex_74.Thm_P2M_GlobalTheory_SymBridge_PsiStep_valuation_one__6b865a10df6d
-- name    : P2M_GlobalTheory_SymBridge_PsiStep_valuation_one__6b865a10df6d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:56:15.064348+00:00
-- url     : https://prove2.me/theorems/4c745543-3d74-5548-9591-9f6455cceec8
-- title:
--   P2 M Global Theory Sym Bridge Psi Step valuation one  6b865a10df6d: P2 M Global Theory Sym Bridge Psi Step valuation one  6b865a10df6d
-- statement:
--   The P2 M Global Theory Sym Bridge Psi Step valuation one  6b865a10df6d construction uses the P2 M Global Theory Sym Bridge Psi Step valuation one  6b865a10df6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L44-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiDatumAgreeColumnDatumAtTypePrime.lean#L44-L65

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
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem P2M_GlobalTheory_SymBridge_PsiStep_valuation_one__6b865a10df6d : LocE.vP P (qOf P) (1 : E) = 0 := by sorry

alias «GlobalTheory».«SymBridge».«PsiStep».«valuation_one₂» := P2M_GlobalTheory_SymBridge_PsiStep_valuation_one__6b865a10df6d
