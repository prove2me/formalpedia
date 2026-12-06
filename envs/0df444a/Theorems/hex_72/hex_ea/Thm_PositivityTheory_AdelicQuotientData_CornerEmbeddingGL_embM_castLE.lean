-- Prove2me | Theorems.hex_72.hex_ea.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_embM_castLE
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.embM_castLE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:59:21.78413+00:00
-- url     : https://prove2.me/theorems/72eae3dd-aad6-5239-a039-1c25cfe9e2bc
-- title:
--   Corner Embedding GL: emb M cast LE
-- statement:
--   The Corner Embedding GL construction uses the emb M cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L24-L26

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

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.embM_castLE (h : k ≤ m) (A : Matrix (Fin k) (Fin k) R) (i c : Fin k) :
    embM m A (Fin.castLE h i) (Fin.castLE h c) = A i c := by sorry
