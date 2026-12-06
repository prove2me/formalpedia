-- Prove2me | Theorems.hex_54.hex_07.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_apply_of
-- name    : PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.blkU_apply_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:02:20.650372+00:00
-- url     : https://prove2.me/theorems/5407ece6-31e3-59e7-86b4-12d52cd7c8cb
-- title:
--   Transform Embedding Blocks: blk U apply of
-- statement:
--   The Transform Embedding Blocks construction uses the blk U apply of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L75-L80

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

theorem PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.blkU_apply_of {R : Type} [CommRing R] {a r n : ℕ} (x : UnipotentBlockColumnIndex a r n → R) (i c : Fin a)
    (h : ∀ t : UnipotentBlockColumnIndex a r n, ¬ (t.1.1 = i ∧ t.1.2 = c)) :
    (blkU x).val i c = (1 : Matrix (Fin a) (Fin a) R) i c := by sorry
