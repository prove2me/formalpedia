-- Prove2me | Theorems.hex_6e.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resChi_sub_of_bases_847804a5fb21
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resChi_sub_of_bases_847804a5fb21
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:24:58.431566+00:00
-- url     : https://prove2.me/theorems/6e36a4ca-c759-52a5-b87d-a1cc81cecddc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Chi sub of bases 847804a5fb21: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Chi sub of bases 847804a5fb21
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Chi sub of bases 847804a5fb21 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index res Chi sub of bases 847804a5fb21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L164-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L164-L259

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resChi_sub_of_bases_847804a5fb21 (d d' : HSMDatum D Ω κ) (B : Matrix (Ix κ) (Ix κ) ℚ) (hB : IsInvMat B)
    (hx : d'.x = matAct B d.x)
    (hG : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), resGram d' n b = resGram d n fun k => matSubst B (b k))
    (n : ℕ) {r r' : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ} {b' : Fin r' → MvPolynomial (Ix κ) ℚ}
    (hb : IsSecBasis d.x n b) (hb' : IsSecBasis d'.x n b') :
    -(1 / 2) * Real.log (resGram d' n b').det - -(1 / 2) * Real.log (resGram d n b).det =
      latLogIndex d.x d'.x n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«resChi_sub_of_bases» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resChi_sub_of_bases_847804a5fb21
