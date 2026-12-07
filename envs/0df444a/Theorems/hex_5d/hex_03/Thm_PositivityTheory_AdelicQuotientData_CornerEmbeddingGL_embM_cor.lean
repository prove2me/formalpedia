-- Prove2me | Theorems.hex_5d.hex_03.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_embM_cor
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.embM_cor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:35.45379+00:00
-- url     : https://prove2.me/theorems/5d032b83-9443-53b5-87db-54d9ce673b1a
-- title:
--   Corner Embedding GL: emb M cor
-- statement:
--   The Corner Embedding GL construction uses the emb M cor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L80-L87

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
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
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {R : Type} [CommRing R] {k m : ℕ}

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.embM_cor (h : k ≤ m) (M : Matrix (Fin m) (Fin m) R)
    (hM : ∀ i c : Fin m, (k ≤ (i : ℕ) ∨ k ≤ (c : ℕ)) → M i c = (1 : Matrix (Fin m) (Fin m) R) i c) :
    embM m (cor h M) = M := by sorry
