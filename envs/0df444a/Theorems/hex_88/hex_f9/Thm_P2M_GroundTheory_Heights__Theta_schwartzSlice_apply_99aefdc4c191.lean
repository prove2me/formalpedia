-- Prove2me | Theorems.hex_88.hex_f9.Thm_P2M_GroundTheory_Heights__Theta_schwartzSlice_apply_99aefdc4c191
-- name    : P2M_GroundTheory_Heights__Theta_schwartzSlice_apply_99aefdc4c191
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:31.686729+00:00
-- url     : https://prove2.me/theorems/88f9b011-f24f-5cbb-a653-4406729fab47
-- title:
--   P2 M Ground Theory Heights  Theta schwartz Slice apply 99aefdc4c191: P2 M Ground Theory Heights  Theta schwartz Slice apply 99aefdc4c191
-- statement:
--   The P2 M Ground Theory Heights  Theta schwartz Slice apply 99aefdc4c191 construction uses the P2 M Ground Theory Heights  Theta schwartz Slice apply 99aefdc4c191 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierSchwartz.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/PartialFourierSchwartz.lean#L48-L49

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open MeasureTheory SchwartzMap Real Complex Filter Topology
open scoped FourierTransform ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem P2M_GroundTheory_Heights__Theta_schwartzSlice_apply_99aefdc4c191 (F : 𝓢(V₁ × (EuclideanSpace ℝ ι), E)) (x : V₁) (v : (EuclideanSpace ℝ ι)) :
    schwartzSlice F x v = F (x, v) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«schwartzSlice_apply» := P2M_GroundTheory_Heights__Theta_schwartzSlice_apply_99aefdc4c191
