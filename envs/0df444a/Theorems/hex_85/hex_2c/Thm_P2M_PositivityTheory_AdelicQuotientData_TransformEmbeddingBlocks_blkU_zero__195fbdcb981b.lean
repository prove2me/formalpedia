-- Prove2me | Theorems.hex_85.hex_2c.Thm_P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_zero__195fbdcb981b
-- name    : P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_zero__195fbdcb981b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:33.90093+00:00
-- url     : https://prove2.me/theorems/852c73b3-4f75-57d0-a262-765c16b9befe
-- title:
--   P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks blk U zero  195fbdcb981b: P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks blk U zero  195fbdcb981b
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks blk U zero  195fbdcb981b construction uses the P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks blk U zero  195fbdcb981b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L180-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L180-L180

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

theorem P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_zero__195fbdcb981b {a j : ℕ} : (blkU (0 : UnipotentBlockColumnIndex a j j → Ad E) : GA E a) = 1 := by sorry

alias «PositivityTheory».«AdelicQuotientData».«TransformEmbeddingBlocks».«blkU_zero'» := P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_zero__195fbdcb981b
