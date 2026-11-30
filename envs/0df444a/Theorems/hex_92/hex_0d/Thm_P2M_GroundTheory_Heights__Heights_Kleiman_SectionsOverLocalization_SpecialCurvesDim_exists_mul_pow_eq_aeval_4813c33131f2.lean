-- Prove2me | Theorems.hex_92.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_mul_pow_eq_aeval_4813c33131f2
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_mul_pow_eq_aeval_4813c33131f2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:21.354846+00:00
-- url     : https://prove2.me/theorems/920d3ff2-8c37-52a5-bce5-d5393a8c738c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists mul pow eq aeval 4813c33131f2: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization S
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists mul pow eq aeval 4813c33131f2 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists mul pow eq aeval 4813c33131f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L166-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L166-L188

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_mul_pow_eq_aeval_4813c33131f2 {ι₀ : Type} (x : ι₀ → Ω) (j : Unit → ι₀) (c₀ : ι₀) (hj : x (j ()) ≠ 0) {a : Ω}
    (ha : a ∈ chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) j) :
    ∃ (D : ℕ) (g : MvPolynomial ι₀ O), a * (x (j ()) / x c₀) ^ D = aeval (fun l => x l / x c₀) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesDim».«exists_mul_pow_eq_aeval» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_mul_pow_eq_aeval_4813c33131f2
