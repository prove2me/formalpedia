-- Prove2me | Theorems.hex_60.hex_db.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_segreJoin_3de22e774062
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_segreJoin_3de22e774062
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:44.492122+00:00
-- url     : https://prove2.me/theorems/60dbcfe5-17ed-527c-862b-9b76d1326a8f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb Fn segre Join 3de22e774062: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb Fn segre Join 3de22e774062 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num hilb Fn segre Join 3de22e774062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L340-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L340-L353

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
variable {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_segreJoin_3de22e774062 (y : (Σ k, ι k) → Ω) (D : Unit ⊕ K → ℤ) (hD : ∀ j, 0 ≤ D j) :
    NumbersDVR.hilbFn (mIdealOver F (segreJoin y)) D = NumbersDVR.hilbFn (mIdealOver F y) (shiftDeg D) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«hilbFn_segreJoin» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_segreJoin_3de22e774062
