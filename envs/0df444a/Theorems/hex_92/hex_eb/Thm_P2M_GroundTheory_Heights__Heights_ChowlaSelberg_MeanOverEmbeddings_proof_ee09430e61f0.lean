-- Prove2me | Theorems.hex_92.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_MeanOverEmbeddings_proof_ee09430e61f0
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_MeanOverEmbeddings_proof_ee09430e61f0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:26.707909+00:00
-- url     : https://prove2.me/theorems/92eba502-1194-5b61-a2a1-4907680f8ff9
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Mean Over Embeddings proof ee09430e61f0: P2 M Ground Theory Heights  Heights Chowla Selberg Mean Over Embeddings proof ee09430e61f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Mean Over Embeddings proof ee09430e61f0 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Mean Over Embeddings proof ee09430e61f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L171-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L171-L201

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
import Theorems.hex_57.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PeriodLatticeCM_proof_b4027bd7b5fa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_MeanOverEmbeddings_proof_ee09430e61f0 {S : PrimeDiscriminant K} {F : CMFamily K}
    (hScale : PhScale.Statement) (hConj : WConjugate.Statement S F) (hIdeal : WIdeal.Statement S)
    (hArea : IdealInvArea.Statement S) :
    MeanOverEmbeddings.Statement S F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«MeanOverEmbeddings».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_MeanOverEmbeddings_proof_ee09430e61f0
