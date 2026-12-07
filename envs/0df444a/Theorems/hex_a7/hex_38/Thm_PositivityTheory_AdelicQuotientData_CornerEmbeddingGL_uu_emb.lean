-- Prove2me | Theorems.hex_a7.hex_38.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_uu_emb
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.uu_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:33.722979+00:00
-- url     : https://prove2.me/theorems/a73848ec-7e18-50fd-97d8-d7ba9befd138
-- title:
--   Corner Embedding GL: uu emb
-- statement:
--   The Corner Embedding GL construction uses the uu emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L295-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L295-L314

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
variable {E : Type} [Field E] [NumberField E] {k m : ℕ} {ι : GA E k →* GA E m}

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.uu_emb (h : k ≤ m) (hι : IsEmb ι) (n : GA E k) : UU 0 (ι n) ↔ UU 0 n := by sorry
