-- Prove2me | Theorems.hex_9e.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_mem_pts_170b56317785
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_mem_pts_170b56317785
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:55.246826+00:00
-- url     : https://prove2.me/theorems/9eab9873-9566-525e-a298-affeae01f1d1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt mem pts 170b56317785: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt mem pts 170b56317785
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt mem pts 170b56317785 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt mem pts 170b56317785 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L138-L140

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
variable {J : Type} [Fintype J]
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_mem_pts_170b56317785 {x : J → Ω} {z : J → ℂ} (hz : z ∈ pts (coordIdeal ℤ x)) :
    conjPt z ∈ pts (coordIdeal ℤ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«conjPt_mem_pts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_mem_pts_170b56317785
