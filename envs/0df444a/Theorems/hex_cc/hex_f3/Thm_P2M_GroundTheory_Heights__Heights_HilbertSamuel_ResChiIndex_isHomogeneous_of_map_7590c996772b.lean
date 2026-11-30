-- Prove2me | Theorems.hex_cc.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_isHomogeneous_of_map_7590c996772b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_isHomogeneous_of_map_7590c996772b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:22.183622+00:00
-- url     : https://prove2.me/theorems/ccf356a1-9e43-4b19-b8b8-ecf88ef34715
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index is Homogeneous of map 7590c996772b: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index is Homogeneous of map 7590c996772b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index is Homogeneous of map 7590c996772b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index is Homogeneous of map 7590c996772b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L34-L42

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
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_isHomogeneous_of_map_7590c996772b {f : MvPolynomial J ℚ} {n : ℕ} (hf : f.IsHomogeneous n) {N : ℕ}
    {g : MvPolynomial J ℤ} (hg : map (Int.castRingHom ℚ) g = C (N : ℚ) * f) : g.IsHomogeneous n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«isHomogeneous_of_map» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_isHomogeneous_of_map_7590c996772b
