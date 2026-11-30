-- Prove2me | Theorems.hex_80.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_det_resGram_fa57c1f1818d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_det_resGram_fa57c1f1818d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:16:23.583552+00:00
-- url     : https://prove2.me/theorems/80f6b1cc-e26b-4b02-b5f6-183463b4eebc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym det res Gram fa57c1f1818d: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym det res Gram fa57c1f1818d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym det res Gram fa57c1f1818d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym det res Gram fa57c1f1818d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L253-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L253-L270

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_det_resGram_fa57c1f1818d (d : HSMDatum D Ω κ) {n r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ}
    (hb : ∀ k, ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b k = map (Int.castRingHom ℚ) f) :
    (resGram d n b).det = (bGram (symMeasure d) (fun k => secFun (b k)) (wgt d.m n)).det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«det_resGram» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_det_resGram_fa57c1f1818d
