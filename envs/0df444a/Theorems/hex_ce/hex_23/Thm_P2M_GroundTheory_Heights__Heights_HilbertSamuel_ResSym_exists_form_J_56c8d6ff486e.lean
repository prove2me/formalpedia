-- Prove2me | Theorems.hex_ce.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_exists_form_J_56c8d6ff486e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_exists_form_J_56c8d6ff486e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:10.535947+00:00
-- url     : https://prove2.me/theorems/ce236da2-26ae-59b7-8990-8231b1485c5c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym exists form J 56c8d6ff486e: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym exists form J 56c8d6ff486e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym exists form J 56c8d6ff486e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym exists form J 56c8d6ff486e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L79-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L79-L94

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_exists_form_J_56c8d6ff486e (d : HSMDatum D Ω κ) :
    ∃ (g : MvPolynomial (Ix κ) ℤ) (N : ℕ), g ∈ d.J ∧ g.IsHomogeneous N ∧ aeval d.x g ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«exists_form_J» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_exists_form_J_56c8d6ff486e
