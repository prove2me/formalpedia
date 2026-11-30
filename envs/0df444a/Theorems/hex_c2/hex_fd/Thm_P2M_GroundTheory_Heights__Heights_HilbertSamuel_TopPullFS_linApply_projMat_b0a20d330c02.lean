-- Prove2me | Theorems.hex_c2.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_linApply_projMat_b0a20d330c02
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_linApply_projMat_b0a20d330c02
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:13.856894+00:00
-- url     : https://prove2.me/theorems/c2fd389b-c0a4-5b45-8e83-99486647139f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS lin Apply proj Mat b0a20d330c02: P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS lin Apply proj Mat b0a20d330c02
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS lin Apply proj Mat b0a20d330c02 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS lin Apply proj Mat b0a20d330c02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopPullFS.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopPullFS.lean#L19-L27

import Mathlib
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_02.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameImage
import Definitions.hex_74.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraphDeg
import Definitions.hex_aa.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FirstPointNeSecondPoint
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_3a.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTopPullFS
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TopPullFS
variable {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_linApply_projMat_b0a20d330c02 (e : Fin (D + 1) → Ix κ) (z : Ix κ → ℂ) (k : Fin (D + 1)) :
    linApply (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e) z ⟨(), k⟩ = z (e k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TopPullFS».«linApply_projMat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_linApply_projMat_b0a20d330c02
