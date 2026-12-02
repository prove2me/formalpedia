-- Prove2me | Theorems.hex_67.hex_07.Thm_SheetDecomposition_sesq_eq_herm
-- name    : SheetDecomposition.sesq_eq_herm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:23:10.092185+00:00
-- url     : https://prove2.me/theorems/67077bf6-28d7-57aa-8506-be7f401a7a35
-- title:
--   Sheet Decomposition: sesq eq herm
-- statement:
--   The Sheet Decomposition construction uses the sesq eq herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolModel.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolModel.lean#L17-L23

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Definitions.hex_b1.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLatticeEmbeddingStatement
import Definitions.hex_ce.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SkewHermitianFormExists
import Definitions.hex_58.hex_38.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
  GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol

theorem SheetDecomposition.sesq_eq_herm {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
    (h : GroundTheory.Automorphic.HermitianForm (maximalRealSubfield E) E (Fin N → E)) (r : E) (x y : Fin N → E) :
    herm (r • (GroundTheory.Automorphic.gram h.toSesq (Pi.basisFun E (Fin N)))ᵀ) x y = r * h.toSesq y x := by sorry
