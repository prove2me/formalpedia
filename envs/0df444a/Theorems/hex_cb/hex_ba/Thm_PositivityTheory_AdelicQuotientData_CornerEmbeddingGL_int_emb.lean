-- Prove2me | Theorems.hex_cb.hex_ba.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_int_emb
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.int_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:23:57.759287+00:00
-- url     : https://prove2.me/theorems/cbba05c7-33fe-5efe-8c11-47828392ea8b
-- title:
--   Corner Embedding GL: int emb
-- statement:
--   The Corner Embedding GL construction uses the int emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L252-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L252-L273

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {k m : ℕ}
  {ι : GL (Fin k) F →* GL (Fin m) F}

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.int_emb (hι : IsEmb ι) (κ : GL (Fin k) F) (hκ : κ ∈ GLnLocal.integralGL F k) :
    ι κ ∈ GLnLocal.integralGL F m := by sorry
