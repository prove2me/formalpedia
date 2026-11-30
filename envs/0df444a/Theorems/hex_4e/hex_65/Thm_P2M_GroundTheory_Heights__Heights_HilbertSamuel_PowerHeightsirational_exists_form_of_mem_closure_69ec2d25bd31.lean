-- Prove2me | Theorems.hex_4e.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_form_of_mem_closure_69ec2d25bd31
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_form_of_mem_closure_69ec2d25bd31
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:24:17.442591+00:00
-- url     : https://prove2.me/theorems/4e65d1be-29cd-51fa-abbc-c2f7f40d2a22
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists form of mem closure 69ec2d25bd31: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists form
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists form of mem closure 69ec2d25bd31 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists form of mem closure 69ec2d25bd31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L191-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L191-L205

import Mathlib
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_88.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNefGeneric
import Definitions.hex_01.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerHeightsirational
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerHeightsirational
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_form_of_mem_closure_69ec2d25bd31 {N : ℕ} (y : (Σ k, ι k) → Ω) (v : Fin N → Ω) {x : Ω}
    (hx : x ∈ AddSubgroup.closure (Set.range v)) :
    ∃ g : MRing (addIdx ι N), IsMultiHomog g (blockDeg (none : Option K) 1) ∧ aeval (addBlock y v) g = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerHeightsirational».«exists_form_of_mem_closure» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_form_of_mem_closure_69ec2d25bd31
