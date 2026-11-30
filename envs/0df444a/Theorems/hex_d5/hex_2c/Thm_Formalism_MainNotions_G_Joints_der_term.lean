-- Prove2me | Theorems.hex_d5.hex_2c.Thm_Formalism_MainNotions_G_Joints_der_term
-- name    : Formalism.MainNotions.G.Joints.der_term
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:17.644216+00:00
-- url     : https://prove2.me/theorems/d52cd1fd-6f00-5145-af75-79929b56ddb0
-- title:
--   Joints: der term
-- statement:
--   The Joints construction uses the der term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L373-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L373-L392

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

theorem Formalism.MainNotions.G.Joints.der_term {K : Type*} [Field K] {r : ℕ} (P : ℕ) (M rho l be : Fin r → ℕ)
    (hl : ∀ a, M a ≤ rho a + P * l a) (x : K) :
    C (x * ∏ a, (((be a).choose (l a) : ℕ) : K)) * monoL (K := K) (derTriple P M rho l).1 *
        monoL (K := K) (fun a => P * (be a - l a + (derTriple P M rho l).2.1 a)) =
      C (x * ∏ a, (((be a).choose (l a) : ℕ) : K)) * monoL fun a => rho a + P * be a - M a := by sorry
