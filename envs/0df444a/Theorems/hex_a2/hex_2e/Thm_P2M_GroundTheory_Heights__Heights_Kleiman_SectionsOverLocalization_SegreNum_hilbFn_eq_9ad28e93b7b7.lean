-- Prove2me | Theorems.hex_a2.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_eq_9ad28e93b7b7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_eq_9ad28e93b7b7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:46.194644+00:00
-- url     : https://prove2.me/theorems/a22ead23-9161-52e5-99b4-f5ce72cb808c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb Fn eq 9ad28e93b7b7: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb Fn eq 9a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb Fn eq 9ad28e93b7b7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb Fn eq 9ad28e93b7b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L235-L237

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
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_eq_9ad28e93b7b7 [Fintype K] (y : (Σ k, ι k) → Ω) (m : K → ℤ) (hm : ∀ k, 0 ≤ m k) :
    NumbersDVR.hilbFn (mIdealOver F y) m = (Module.finrank F (vals F y fun k => (m k).toNat) : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«hilbFn_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_eq_9ad28e93b7b7
