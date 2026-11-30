-- Prove2me | Theorems.hex_49.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_mem_span_rat_sec_4b09d0c43c34
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_mem_span_rat_sec_4b09d0c43c34
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:17.440529+00:00
-- url     : https://prove2.me/theorems/4976752c-7355-5a8d-a4a0-927d8c8cbd91
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index mem span rat sec 4b09d0c43c34: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index mem span rat sec 4b09d0c43c34
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index mem span rat sec 4b09d0c43c34 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index mem span rat sec 4b09d0c43c34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L69-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L69-L96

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_mem_span_rat_sec_4b09d0c43c34 (A : Matrix J J ℚ) (x : J → Ω) (n : ℕ) :
    ∀ s ∈ sec ℤ (matAct A x) n, s ∈ Submodule.span ℚ (sec ℤ x n : Set Ω) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«mem_span_rat_sec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_mem_span_rat_sec_4b09d0c43c34
