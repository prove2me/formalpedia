-- Prove2me | Theorems.hex_80.hex_f5.Thm_P2M_GlobalTheory_CompanionTheory_HCRep_TraceCas_trace_cc__false_fef63e37a6fa
-- name    : P2M_GlobalTheory_CompanionTheory_HCRep_TraceCas_trace_cc__false_fef63e37a6fa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T17:48:44.889495+00:00
-- url     : https://prove2.me/theorems/80f5814e-1333-5026-aba9-46a12848250c
-- title:
--   P2 M Global Theory Companion Theory HCRep Trace Cas trace cc  false fef63e37a6fa: P2 M Global Theory Companion Theory HCRep Trace Cas trace cc  false fef63e37a6fa
-- statement:
--   The P2 M Global Theory Companion Theory HCRep Trace Cas trace cc  false fef63e37a6fa construction uses the P2 M Global Theory Companion Theory HCRep Trace Cas trace cc  false fef63e37a6fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OmegaOperatorEqCasimirSum.lean#L159-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OmegaOperatorEqCasimirSum.lean#L159-L164

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Definitions.hex_dc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOperatorEqCasimirSum
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCRep GlobalTheory.CompanionTheory.HCRep.TraceCas
open AutomorphicForm GlobalTheory.CompanionTheory.ArchSmooth GlobalTheory.CompanionTheory.HCRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_HCRep_TraceCas_trace_cc__false_fef63e37a6fa (w : InfinitePlace E) (i j : Fin a) (Y : (isExpLieAlgebra E a).lieSubalgebra) :
    archTraceForm E a (cc' ((w, i, j), false)) Y = (coordL Y i j w).re := by sorry

alias «GlobalTheory».«CompanionTheory».«HCRep».«TraceCas».«trace_cc'_false» := P2M_GlobalTheory_CompanionTheory_HCRep_TraceCas_trace_cc__false_fef63e37a6fa
