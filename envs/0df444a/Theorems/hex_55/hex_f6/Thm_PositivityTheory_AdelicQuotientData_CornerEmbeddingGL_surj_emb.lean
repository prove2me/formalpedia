-- Prove2me | Theorems.hex_55.hex_f6.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_surj_emb
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.surj_emb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:07:50.384623+00:00
-- url     : https://prove2.me/theorems/55f6bc76-6e01-5d41-a031-4b78432335f0
-- title:
--   Corner Embedding GL: surj emb
-- statement:
--   The Corner Embedding GL construction uses the surj emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L145-L151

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
variable {ι : GL (Fin k) R →* GL (Fin m) R}

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.surj_emb (h : k ≤ m) (hι : IsEmb ι) (x : GL (Fin m) R) (hx : GlobalTheory k x) : ∃ g, x = ι g := by sorry
