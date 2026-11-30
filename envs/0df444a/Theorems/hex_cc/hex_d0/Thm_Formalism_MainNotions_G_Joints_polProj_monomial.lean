-- Prove2me | Theorems.hex_cc.hex_d0.Thm_Formalism_MainNotions_G_Joints_polProj_monomial
-- name    : Formalism.MainNotions.G.Joints.polProj_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:14:18.226144+00:00
-- url     : https://prove2.me/theorems/ccd085c7-4112-44c0-bcd9-861c6b4759ef
-- title:
--   Joints: pol Proj monomial
-- statement:
--   The Joints construction uses the pol Proj monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1354-L1363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1354-L1363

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.polProj_monomial (d : ι → ℕ) (m : ι × Fin r →₀ ℕ) (c : K) :
    polProj K d (monomial m c) = if (∀ i, multideg m i = d i) then monomial m c else 0 := by sorry
