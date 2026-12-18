-- Prove2me | Theorems.hex_79.hex_63.Thm_GlobalTheory_FlagConcat_shortExact_pullback
-- name    : GlobalTheory.FlagConcat.shortExact_pullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:50:26.256026+00:00
-- url     : https://prove2.me/theorems/7963ce9d-6976-5cc8-93cf-eeab6eb0108c
-- title:
--   Flag Concat: short Exact pullback
-- statement:
--   The Flag Concat construction uses the short Exact pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMetricFlagIsometry.lean#L203-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMetricFlagIsometry.lean#L203-L216

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_bf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricFlagIsometry
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.FlagChain
open GlobalTheory.VBExt (AdaptedChart)
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FlagConcat
variable {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] {W G Q' Q : 𝒞} {f : W ⟶ G} {α : W ⟶ Q'} {κ : G ⟶ Q} {ι : Q' ⟶ Q}

theorem GlobalTheory.FlagConcat.shortExact_pullback (sq : IsPullback f α κ ι) {K : 𝒞} {s : K ⟶ G} {z : s ≫ κ = 0}
    (hS : (ShortComplex.mk s κ z).ShortExact) :
    (ShortComplex.mk (sq.lift s 0 (by rw [z, zero_comp])) α (sq.lift_snd _ _ _)).ShortExact := by sorry
