-- Prove2me | Theorems.hex_66.hex_d1.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_apply
-- name    : PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.blkU_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:09:16.184929+00:00
-- url     : https://prove2.me/theorems/66d1fe13-e4a2-5459-a94b-b829b2b4f816
-- title:
--   Transform Embedding Blocks: blk U apply
-- statement:
--   The Transform Embedding Blocks construction uses the blk U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L69-L73

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_45.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TransformEmbeddingBlocks
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
variable {E : Type} [Field E] [NumberField E]

theorem PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.blkU_apply {R : Type} [CommRing R] {a r n : ℕ} (x : UnipotentBlockColumnIndex a r n → R) (i c : Fin a) :
    (blkU x).val i c = (1 : Matrix (Fin a) (Fin a) R) i c + ∑ t, if t.1.1 = i ∧ t.1.2 = c then x t else 0 := by sorry
