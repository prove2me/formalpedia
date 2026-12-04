-- Prove2me | Theorems.hex_c0.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_AdjQuot_HasNGQuot_of_ind__right_e4d48828d6d8
-- name    : P2M_GlobalTheory_CompanionTheory_AdjQuot_HasNGQuot_of_ind__right_e4d48828d6d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:46.693532+00:00
-- url     : https://prove2.me/theorems/c08d68ff-cbb4-5f71-a90c-a1bc7900d153
-- title:
--   P2 M Global Theory Companion Theory Adj Quot Has NGQuot of ind  right e4d48828d6d8: P2 M Global Theory Companion Theory Adj Quot Has NGQuot of ind  right e4d48828d6d8
-- statement:
--   The P2 M Global Theory Companion Theory Adj Quot Has NGQuot of ind  right e4d48828d6d8 construction uses the P2 M Global Theory Companion Theory Adj Quot Has NGQuot of ind  right e4d48828d6d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentQuotientOfTwoSegment.lean#L193-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentQuotientOfTwoSegment.lean#L193-L197

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.ProdReorder
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjQuot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {r t N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_AdjQuot_HasNGQuot_of_ind__right_e4d48828d6d8 {Y : Type} [AddCommGroup Y] [Module ℂ Y] (hG : GlobalTheory.BZSeg.GenericProdIff k)
    (e : r + t = N) {π : Representation ℂ (GL (Fin t) k) V} {A : Representation ℂ (GL (Fin r) k) U}
    {σ : Representation ℂ (GL (Fin N) k) Y} (hπ : IsSmooth π) (hA : IsSmooth A) (hU : Nontrivial U)
    (h : HasNGQuot π) (φ : Nonempty (σ.Equiv (ind₂ (stdSum e) (extTensor A π)))) : HasNGQuot σ := by sorry

alias «GlobalTheory».«CompanionTheory».«AdjQuot».«HasNGQuot».«of_ind₂_right» := P2M_GlobalTheory_CompanionTheory_AdjQuot_HasNGQuot_of_ind__right_e4d48828d6d8
