-- Prove2me | Theorems.hex_5b.hex_f1.Thm_GlobalTheory_DvrDeg_exists_isPullQk_surj
-- name    : GlobalTheory.DvrDeg.exists_isPullQk_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:46:23.625312+00:00
-- url     : https://prove2.me/theorems/5bf14691-b7ff-508a-8d15-7f2caac168ba
-- title:
--   Dvr Deg: exists is Pull Qk surj
-- statement:
--   The Dvr Deg construction uses the exists is Pull Qk surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsDegenerationDataExtensionOverDvr.lean#L221-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsDegenerationDataExtensionOverDvr.lean#L221-L229

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DvrDeg
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull
attribute [local instance] Over.cartesianMonoidalCategory
variable (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
variable {V K}

theorem GlobalTheory.DvrDeg.exists_isPullQk_surj (hG : GlobalFnsSt) {D₀ : DegPre V} {D : DegPre K} (hD : IsPullDeg (algebraMap V K) D₀ D)
    {k : ℕ} (q' : QkPt D (FractionRing K) k) : ∃ q, IsPullQk hD q q' := by sorry
