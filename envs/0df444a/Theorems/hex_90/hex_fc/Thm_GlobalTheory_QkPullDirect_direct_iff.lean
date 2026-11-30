-- Prove2me | Theorems.hex_90.hex_fc.Thm_GlobalTheory_QkPullDirect_direct_iff
-- name    : GlobalTheory.QkPullDirect.direct_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:25:59.823602+00:00
-- url     : https://prove2.me/theorems/90fcc8d5-5dd0-5908-ba2f-36e659b36a8a
-- title:
--   Qk Pull Direct: direct iff
-- statement:
--   The Qk Pull Direct construction uses the direct iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L77-L86

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_b7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem GlobalTheory.QkPullDirect.direct_iff (hD : IsPullDeg φ D D') [Algebra (FractionRing R) (FractionRing R')] {k : ℕ}
    {p : QkPt D (FractionRing R) k} {q₀ : QkPt D (FractionRing R') k}
    (h : QkExt (algebraMap (FractionRing R) (FractionRing R')) p q₀) (q : QkPt D' (FractionRing R') k) :
    (q.y = hD.xe.symm q₀.y ∧ IsPullGtF φ hD (FractionRing R') q₀.g q.g) ↔ (hD.xe q.y = p.y ∧
      q.g.b.left ≫ prOf hD = spMap (algebraMap (FractionRing R) (FractionRing R')) ≫ p.g.b.left ∧
      ∀ x, GenThrough hD.w DegPre.gtε (q.g.s x) (p.g.s (hD.xe x))
        (spMap (algebraMap (FractionRing R) (FractionRing R')))) := by sorry
