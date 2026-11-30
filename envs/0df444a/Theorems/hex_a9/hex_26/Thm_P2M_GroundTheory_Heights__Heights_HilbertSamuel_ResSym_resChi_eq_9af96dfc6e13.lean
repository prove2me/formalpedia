-- Prove2me | Theorems.hex_a9.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resChi_eq_9af96dfc6e13
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resChi_eq_9af96dfc6e13
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:21:50.130379+00:00
-- url     : https://prove2.me/theorems/a92656e7-b666-5e85-aaf5-09130640c170
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym res Chi eq 9af96dfc6e13: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym res Chi eq 9af96dfc6e13
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym res Chi eq 9af96dfc6e13 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym res Chi eq 9af96dfc6e13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L272-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L272-L277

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resChi_eq_9af96dfc6e13 (d : HSMDatum D Ω κ) (n : ℕ)
    (h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis d.x n p.2) :
    resChi d n = -(1 / 2) * Real.log
      (bGram (symMeasure d) (fun k => secFun (h.choose.2 k)) (wgt d.m n)).det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«resChi_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resChi_eq_9af96dfc6e13
