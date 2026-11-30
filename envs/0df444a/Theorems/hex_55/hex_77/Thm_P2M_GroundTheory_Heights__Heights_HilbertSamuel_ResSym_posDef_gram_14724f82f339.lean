-- Prove2me | Theorems.hex_55.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:05.730256+00:00
-- url     : https://prove2.me/theorems/557736a0-14b6-5933-8d88-d430ba342e25
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pos Def gram 14724f82f339: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pos Def gram 14724f82f339
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pos Def gram 14724f82f339 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pos Def gram 14724f82f339 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L96-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L96-L190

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339 (d : HSMDatum D Ω κ) {n r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ}
    (hb : IsSecBasis d.x n b) : (bGram (symMeasure d) (fun k => secFun (b k)) (wgt d.m n)).PosDef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«posDef_gram» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339
