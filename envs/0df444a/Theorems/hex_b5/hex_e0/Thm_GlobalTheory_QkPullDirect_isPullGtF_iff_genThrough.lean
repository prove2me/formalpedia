-- Prove2me | Theorems.hex_b5.hex_e0.Thm_GlobalTheory_QkPullDirect_isPullGtF_iff_genThrough
-- name    : GlobalTheory.QkPullDirect.isPullGtF_iff_genThrough
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:25:59.836136+00:00
-- url     : https://prove2.me/theorems/b5e0b8a9-5dd4-52f7-be79-a5b7853df96d
-- title:
--   Qk Pull Direct: is Pull Gt F iff gen Through
-- statement:
--   The Qk Pull Direct construction uses the is Pull Gt F iff gen Through property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L53-L61

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_b7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QkPullDirect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.TorusExt GlobalTheory.ArcPull GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'}

theorem GlobalTheory.QkPullDirect.isPullGtF_iff_genThrough (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
    [Algebra (FractionRing R') F] (g : GtPtF D F) (g' : GtPtF D' F) :
    IsPullGtF φ hD F g g' ↔ g'.b.left ≫ prOf hD = g.b.left ∧
      ∀ x, GenThrough hD.w DegPre.gtε (g'.s x) (g.s (hD.xe x)) (𝟙 _) := by sorry
