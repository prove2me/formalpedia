-- Prove2me | Theorems.hex_be.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_linForm_projMat_4aabd649d92c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_linForm_projMat_4aabd649d92c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:05.882123+00:00
-- url     : https://prove2.me/theorems/bed2c5ac-2893-54ce-84e6-a8c2f42000e2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image lin Form proj Mat 4aabd649d92c: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image lin Form proj Mat 4aabd649d92c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image lin Form proj Mat 4aabd649d92c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image lin Form proj Mat 4aabd649d92c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameImage.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameImage.lean#L15-L23

import Mathlib
import Definitions.hex_02.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameImage
import Definitions.hex_e7.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameImage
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameImage
variable {D : ℕ} {Ω : Type} [Field Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_linForm_projMat_4aabd649d92c (e : Fin (D + 1) → Ix κ) (k : Fin (D + 1)) :
    linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e) ⟨(), k⟩ = X (e k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameImage».«linForm_projMat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_linForm_projMat_4aabd649d92c
