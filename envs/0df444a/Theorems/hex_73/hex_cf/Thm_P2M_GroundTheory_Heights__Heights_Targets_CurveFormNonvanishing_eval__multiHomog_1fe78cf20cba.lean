-- Prove2me | Theorems.hex_73.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveFormNonvanishing_eval__multiHomog_1fe78cf20cba
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveFormNonvanishing_eval__multiHomog_1fe78cf20cba
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:13:33.67164+00:00
-- url     : https://prove2.me/theorems/73cf6a0f-194f-5811-a517-e67fe1c6e29e
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Form Nonvanishing eval  multi Homog 1fe78cf20cba: P2 M Ground Theory Heights  Heights Targets Curve Form Nonvanishing eval  multi Homog 1fe78cf20cba
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Form Nonvanishing eval  multi Homog 1fe78cf20cba construction uses the P2 M Ground Theory Heights  Heights Targets Curve Form Nonvanishing eval  multi Homog 1fe78cf20cba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveFormNonvanishing.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveFormNonvanishing.lean#L17-L35

import Mathlib
import Definitions.hex_f4.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
import Definitions.hex_61.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveDegree
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
import Definitions.hex_e3.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveFormNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveFormNonvanishing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveFormNonvanishing_eval__multiHomog_1fe78cf20cba {L : Type*} [Field L] (f : ℤ →+* L) {g : MRing ι} {d : K → ℕ}
    (hg : IsMultiHomog g d) (c : ∀ k, ι k) (w : (Σ k, ι k) → L) (hw : ∀ k, w ⟨k, c k⟩ ≠ 0) :
    eval₂ f w g = (∏ k, w ⟨k, c k⟩ ^ d k) * eval₂ f (fun p ↦ w p / w ⟨p.1, c p.1⟩) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveFormNonvanishing».«eval₂_multiHomog» := P2M_GroundTheory_Heights__Heights_Targets_CurveFormNonvanishing_eval__multiHomog_1fe78cf20cba
