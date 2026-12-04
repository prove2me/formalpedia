-- Prove2me | Theorems.hex_5c.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_PointDet_algebraMap_rtO
-- name    : GlobalTheory.CompanionTheory.Ar.PointDet.algebraMap_rtO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:01:55.264626+00:00
-- url     : https://prove2.me/theorems/5cad51dd-fb41-5496-a43b-8491dd4df7d2
-- title:
--   Point Det: algebra Map rt O
-- statement:
--   The Point Det construction uses the algebra Map rt O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSqrtNegDiscPoint.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSqrtNegDiscPoint.lean#L47-L49

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_31.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedGroupSmoothRelDim
import Definitions.hex_63.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EmbeddingFactorsThroughCmType
import Definitions.hex_be.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMultLabelRank
import Definitions.hex_ce.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSqrtNegDiscPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PointDet

theorem GlobalTheory.CompanionTheory.Ar.PointDet.algebraMap_rtO {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l) :
    algebraMap (𝓞 c.F) c.F (rtO c) = rtF c := by sorry
