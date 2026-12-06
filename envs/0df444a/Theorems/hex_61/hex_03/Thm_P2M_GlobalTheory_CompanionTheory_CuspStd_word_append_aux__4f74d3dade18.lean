-- Prove2me | Theorems.hex_61.hex_03.Thm_P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__4f74d3dade18
-- name    : P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__4f74d3dade18
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:45:44.796511+00:00
-- url     : https://prove2.me/theorems/6103384b-4564-51c4-bac2-34fb356623d9
-- title:
--   P2 M Global Theory Companion Theory Cusp Std word append aux  4f74d3dade18: P2 M Global Theory Companion Theory Cusp Std word append aux  4f74d3dade18
-- statement:
--   The P2 M Global Theory Companion Theory Cusp Std word append aux  4f74d3dade18 construction uses the P2 M Global Theory Companion Theory Cusp Std word append aux  4f74d3dade18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsGenericOfInjective.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsGenericOfInjective.lean#L68-L72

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

theorem P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__4f74d3dade18 (A B : List (IrrGL k)) {N : ℕ} (h : ∑ a, ((A ++ B).get a).1 = N)
    (h' : ∑ a, (Fin.append A.get B.get a).1 = N) :
    Nonempty ((prodIrr (Fin.append A.get B.get) h').Equiv (prodIrr (A ++ B).get h)) := by sorry

alias «GlobalTheory».«CompanionTheory».«CuspStd».«word_append_aux₂» := P2M_GlobalTheory_CompanionTheory_CuspStd_word_append_aux__4f74d3dade18
