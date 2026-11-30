-- Prove2me | Theorems.hex_b9.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_linForm_projMat_a566d966d110
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_linForm_projMat_a566d966d110
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:02.926263+00:00
-- url     : https://prove2.me/theorems/b923ae74-b867-5c09-83b6-7e956ac1dcc2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free lin Form proj Mat a566d966d110: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free lin Form proj Mat
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free lin Form proj Mat a566d966d110 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Base Pt Free lin Form proj Mat a566d966d110 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameBasePtFree.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameBasePtFree.lean#L14-L24

import Mathlib
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_86.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameBasePtFree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameBasePtFree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_linForm_projMat_a566d966d110 {κ : Type} [Fintype κ] {D : ℕ} (e : Fin (D + 1) → Ix κ) (k : Fin (D + 1)) :
    linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e) ⟨(), k⟩ = X (e k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameBasePtFree».«linForm_projMat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameBasePtFree_linForm_projMat_a566d966d110
