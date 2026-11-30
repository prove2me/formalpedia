-- Prove2me | Theorems.hex_d8.hex_6a.Thm_Formalism_MainNotions_G_Joints_projection_of_isotypic_decomposition
-- name    : Formalism.MainNotions.G.Joints.projection_of_isotypic_decomposition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:21.397469+00:00
-- url     : https://prove2.me/theorems/d86a10c3-78e3-51c6-8b04-d49e362022fa
-- title:
--   Joints: projection of isotypic decomposition
-- statement:
--   The Joints construction uses the projection of isotypic decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1692-L1694
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1692-L1694

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.projection_of_isotypic_decomposition (D : Formalism.BasicNotions.D7) (hC : Formalism.MainNotions.CovariantDegrees.FilteredProjectorCorollaryField D) (hV : Formalism.MainNotions.CovariantDegrees.ShaLengthVersionTwo D) (hdec : PolIsoDecompB) :
    Formalism.MainNotions.PlaneGramData.ArchimedeanSignatureMatching D := by sorry
