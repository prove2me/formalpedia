-- Prove2me | Theorems.hex_9a.hex_24.Thm_Formalism_MainNotions_G_Joints_isoPol_euler
-- name    : Formalism.MainNotions.G.Joints.isoPol_euler
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:19.416001+00:00
-- url     : https://prove2.me/theorems/9a24aaff-0cab-5c50-9381-82d5a3b0c14e
-- title:
--   Joints: iso Pol euler
-- statement:
--   The Joints construction uses the iso Pol euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2282-L2289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2282-L2289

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}

theorem Formalism.MainNotions.G.Joints.isoPol_euler (l : ι) (a : Fin r) (m : ι × Fin r →₀ ℕ) (c : K) :
    (X (l, a) : MvPolynomial (ι × Fin r) K) * pderiv (l, a) (monomial m c) = (m (l, a) : K) • monomial m c := by sorry
