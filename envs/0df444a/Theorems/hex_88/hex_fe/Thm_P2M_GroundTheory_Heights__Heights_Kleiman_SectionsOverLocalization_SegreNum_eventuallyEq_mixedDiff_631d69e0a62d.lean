-- Prove2me | Theorems.hex_88.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventuallyEq_mixedDiff_631d69e0a62d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventuallyEq_mixedDiff_631d69e0a62d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:41.360034+00:00
-- url     : https://prove2.me/theorems/88fe8b81-4e74-5367-a7ea-206ef60f79e2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eventually Eq mixed Diff 631d69e0a62d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eventually Eq mixed Diff 631d69e0a62d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num eventually Eq mixed Diff 631d69e0a62d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L243-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L243-L256

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventuallyEq_mixedDiff_631d69e0a62d {K' : Type} {n : ℕ} (bs : Fin n → K' → ℤ) {h₁ h₂ : (K' → ℤ) → ℤ}
    (h : h₁ =ᶠ[atTop] h₂) : NumbersDVR.mixedDiff bs h₁ =ᶠ[atTop] NumbersDVR.mixedDiff bs h₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«eventuallyEq_mixedDiff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventuallyEq_mixedDiff_631d69e0a62d
