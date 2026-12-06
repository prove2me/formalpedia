-- Prove2me | Theorems.hex_a0.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__b402ac293ec1
-- name    : P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__b402ac293ec1
-- status  : Open
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:17.823901+00:00
-- url     : https://prove2.me/theorems/a0277194-1db7-563f-a5f2-8b55bef8b2e7
-- title:
--   P2 M Global Theory Companion Theory Cusp Std word append aux  b402ac293ec1: P2 M Global Theory Companion Theory Cusp Std word append aux  b402ac293ec1
-- statement:
--   The P2 M Global Theory Companion Theory Cusp Std word append aux  b402ac293ec1 construction uses the P2 M Global Theory Companion Theory Cusp Std word append aux  b402ac293ec1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsGenericOfInjective.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsGenericOfInjective.lean#L63-L66

import Mathlib
import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_34.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoSegmentNongenericQuotient
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_9d.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGenericOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspStd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__b402ac293ec1 (A B : List (IrrGL k)) {r t : ℕ} (hA : ∑ a, (A.get a).1 = r) (hB : ∑ a, (B.get a).1 = t)
    (h' : ∑ a, (Fin.append A.get B.get a).1 = r + t) :
    Nonempty ((prod₂ (prodIrr A.get hA) (prodIrr B.get hB)).Equiv (prodIrr (Fin.append A.get B.get) h')) := by sorry

alias «GlobalTheory».«CompanionTheory».«CuspStd».«word_append_aux₁» := P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__b402ac293ec1
