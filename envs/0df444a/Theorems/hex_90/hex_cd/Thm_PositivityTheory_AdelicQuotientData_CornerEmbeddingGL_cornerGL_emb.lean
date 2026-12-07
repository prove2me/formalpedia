-- Prove2me | Theorems.hex_90.hex_cd.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_cornerGL_emb
-- name    : PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.cornerGL_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:23:42.149474+00:00
-- url     : https://prove2.me/theorems/90cd190c-6987-5fc1-8433-43f67ca4eb8d
-- title:
--   Corner Embedding GL: corner GL emb
-- statement:
--   The Corner Embedding GL construction uses the corner GL emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CornerEmbeddingGL.lean#L130-L135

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

theorem PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.cornerGL_emb {S : Type} [CommRing S] (s : R →ₙ+* S) {ιS : GL (Fin k) S →* GL (Fin m) S} (hι : IsEmb ι)
    (hS : IsEmb ιS) (g : GL (Fin k) R) : ιS (cornerGL k s g) = cornerGL m s (ι g) := by sorry
