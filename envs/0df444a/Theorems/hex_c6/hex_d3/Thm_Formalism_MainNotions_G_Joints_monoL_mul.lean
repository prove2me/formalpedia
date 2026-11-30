-- Prove2me | Theorems.hex_c6.hex_d3.Thm_Formalism_MainNotions_G_Joints_monoL_mul
-- name    : Formalism.MainNotions.G.Joints.monoL_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:45:43.381152+00:00
-- url     : https://prove2.me/theorems/c6d3092f-4ff9-5126-a96a-dccbf7c468d0
-- title:
--   Joints: mono L mul
-- statement:
--   The Joints construction uses the mono L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L333-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L333-L337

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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.monoL_mul {K : Type*} [Field K] {r : ℕ} (e e' : Fin r → ℕ) :
    monoL (K := K) e * monoL e' = monoL fun a => e a + e' a := by sorry
