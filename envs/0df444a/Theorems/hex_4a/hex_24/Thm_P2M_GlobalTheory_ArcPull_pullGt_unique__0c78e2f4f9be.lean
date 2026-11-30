-- Prove2me | Theorems.hex_4a.hex_24.Thm_P2M_GlobalTheory_ArcPull_pullGt_unique__0c78e2f4f9be
-- name    : P2M_GlobalTheory_ArcPull_pullGt_unique__0c78e2f4f9be
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:21.256421+00:00
-- url     : https://prove2.me/theorems/4a241484-816e-47c3-b285-21f34d1b1158
-- title:
--   P2 M Global Theory Arc Pull pull Gt unique  0c78e2f4f9be: P2 M Global Theory Arc Pull pull Gt unique  0c78e2f4f9be
-- statement:
--   The P2 M Global Theory Arc Pull pull Gt unique  0c78e2f4f9be construction uses the P2 M Global Theory Arc Pull pull Gt unique  0c78e2f4f9be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PullQkSurjective.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PullQkSurjective.lean#L93-L98

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hG : GlobalFnsSt) (hF : Compat φ F)

theorem P2M_GlobalTheory_ArcPull_pullGt_unique__0c78e2f4f9be {g₁ g₂ : GtPtF D F} {g' : GtPtF D' F} (h : IsPullGtF φ hD F g₁ g')
    (h' : IsPullGtF φ hD F g₂ g') : g₁ = g₂ := by sorry

alias «GlobalTheory».«ArcPull».«pullGt_unique'» := P2M_GlobalTheory_ArcPull_pullGt_unique__0c78e2f4f9be
