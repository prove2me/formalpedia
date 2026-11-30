-- Prove2me | Theorems.hex_49.hex_d8.Thm_P2M_GlobalTheory_QkPullDirect_gt__of_qkExt_f70b85630419
-- name    : P2M_GlobalTheory_QkPullDirect_gt__of_qkExt_f70b85630419
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:14:24.194868+00:00
-- url     : https://prove2.me/theorems/49d84f88-a818-5277-8dc5-9723256c7ff6
-- title:
--   P2 M Global Theory Qk Pull Direct gt  of qk Ext f70b85630419: P2 M Global Theory Qk Pull Direct gt  of qk Ext f70b85630419
-- statement:
--   The P2 M Global Theory Qk Pull Direct gt  of qk Ext f70b85630419 construction uses the P2 M Global Theory Qk Pull Direct gt  of qk Ext f70b85630419 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsPullQkIffFractionMap.lean#L63-L75

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_b7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem P2M_GlobalTheory_QkPullDirect_gt__of_qkExt_f70b85630419 {F F' : Type} [Field F] [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F']
    {f : F →+* F'} (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F') {k : ℕ}
    {p : QkPt D F k} {q : QkPt D F' k} (h : QkExt f p q) (χ : D.X) (i : Fin 4) :
    D.gtφ F' q.g.b χ i = spMap f ≫ D.gtφ F p.g.b χ i := by sorry

alias «GlobalTheory».«QkPullDirect».«gtφ_of_qkExt» := P2M_GlobalTheory_QkPullDirect_gt__of_qkExt_f70b85630419
