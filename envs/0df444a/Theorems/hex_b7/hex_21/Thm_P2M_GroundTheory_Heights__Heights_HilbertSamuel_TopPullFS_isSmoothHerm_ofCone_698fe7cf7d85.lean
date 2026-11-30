-- Prove2me | Theorems.hex_b7.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_isSmoothHerm_ofCone_698fe7cf7d85
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_isSmoothHerm_ofCone_698fe7cf7d85
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:04.86213+00:00
-- url     : https://prove2.me/theorems/b721d031-349b-53e9-ab77-e024f50026ed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS is Smooth Herm of Cone 698fe7cf7d85: P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS is Smooth Herm of Cone 698fe7cf7d85
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS is Smooth Herm of Cone 698fe7cf7d85 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Top Pull FS is Smooth Herm of Cone 698fe7cf7d85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopPullFS.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTopPullFS.lean#L29-L33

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_isSmoothHerm_ofCone_698fe7cf7d85 {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) :
    IsSmoothHerm (HermLine.ofCone m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TopPullFS».«isSmoothHerm_ofCone» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TopPullFS_isSmoothHerm_ofCone_698fe7cf7d85
