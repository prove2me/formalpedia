-- Prove2me | Theorems.hex_55.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:49.143876+00:00
-- url     : https://prove2.me/theorems/5572034f-873f-590f-8e6e-9eabd7b05739
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous On gram Fun 26152b7f37be: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous On gram Fun 26152b7f37be
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous On gram Fun 26152b7f37be construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous On gram Fun 26152b7f37be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L36-L42

import Mathlib
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.AnForm.M
open scoped ENNReal ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) (n : ℕ)
    (b b' : MvPolynomial (Ix κ) ℚ) :
    ContinuousOn (fun z => starRingEnd ℂ (secFun b z) * secFun b' z * (wgt m n z : ℂ)) {0}ᶜ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«continuousOn_gramFun» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be
