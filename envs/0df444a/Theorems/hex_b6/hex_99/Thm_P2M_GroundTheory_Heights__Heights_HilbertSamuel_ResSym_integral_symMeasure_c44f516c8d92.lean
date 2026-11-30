-- Prove2me | Theorems.hex_b6.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integral_symMeasure_c44f516c8d92
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integral_symMeasure_c44f516c8d92
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:58:01.927055+00:00
-- url     : https://prove2.me/theorems/b699360d-0b64-5897-926a-4aae50570a22
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integral sym Measure c44f516c8d92: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integral sym Measure c44f516c8d92
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integral sym Measure c44f516c8d92 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym integral sym Measure c44f516c8d92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L289-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L289-L324

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integral_symMeasure_c44f516c8d92 (d : HSMDatum D Ω κ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : (Ix κ → ℂ) → E} (hgc : ContinuousOn g {0}ᶜ) (hg : ∀ (c : ℂ) z, c ≠ 0 → g (c • z) = g z) :
    ∫ z, g z ∂(symMeasure d) =
      (2⁻¹ : ℝ) • ((∫ y, g (resPt d y) ∂d.dV) + ∫ y, g (conjPt (resPt d y)) ∂d.dV) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«integral_symMeasure» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integral_symMeasure_c44f516c8d92
