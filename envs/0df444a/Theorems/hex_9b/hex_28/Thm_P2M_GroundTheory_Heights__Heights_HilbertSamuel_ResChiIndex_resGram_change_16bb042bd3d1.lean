-- Prove2me | Theorems.hex_9b.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resGram_change_16bb042bd3d1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resGram_change_16bb042bd3d1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:55.43179+00:00
-- url     : https://prove2.me/theorems/9b286d2a-94fd-5ba4-8ada-5e1b776297fc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Gram change 16bb042bd3d1: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Gram change 16bb042bd3d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Gram change 16bb042bd3d1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Gram change 16bb042bd3d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L104-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L104-L162

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resGram_change_16bb042bd3d1 (d : HSMDatum D Ω κ) {n r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ}
    (hb : ∀ k, ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b k = map (Int.castRingHom ℚ) f)
    (c : Fin r → MvPolynomial (Ix κ) ℚ) (T : Matrix (Fin r) (Fin r) ℚ)
    (hc : ∀ k, ∀ z ∈ pts (coordIdeal ℤ d.x), secFun (c k) z = ∑ l, (T k l : ℂ) * secFun (b l) z) :
    resGram d n c = T.map (Rat.cast : ℚ → ℝ) * resGram d n b * (T.map (Rat.cast : ℚ → ℝ)).transpose := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«resGram_change» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resGram_change_16bb042bd3d1
