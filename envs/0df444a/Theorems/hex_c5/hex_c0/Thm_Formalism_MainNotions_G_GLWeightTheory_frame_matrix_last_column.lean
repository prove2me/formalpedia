-- Prove2me | Theorems.hex_c5.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_matrix_last_column
-- name    : Formalism.MainNotions.G.GLWeightTheory.frame_matrix_last_column
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:35:55.284548+00:00
-- url     : https://prove2.me/theorems/c5c072a9-de15-507e-b655-b3ebedfcc173
-- title:
--   GLWeight Theory: frame matrix last column
-- statement:
--   The GLWeight Theory construction uses the frame matrix last column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L18-L20

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.frame_matrix_last_column {k : Type} [CommRing k] {r : ℕ} [NeZero r] (cc : Fin r → k) (a : Fin r) :
    embed_GL2_standard_swap cc a (lastIdx r) = cc a := by sorry
