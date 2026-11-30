-- Prove2me | Theorems.hex_91.hex_82.Thm_Formalism_MainNotions_J_family_theta_norm_bound
-- name    : Formalism.MainNotions.J.family_theta_norm_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:17.231952+00:00
-- url     : https://prove2.me/theorems/9182dcd1-802a-531a-b713-69f5ee55818c
-- title:
--   J: family theta norm bound
-- statement:
--   The J construction uses the family theta norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L366-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L366-L380

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.J.family_theta_norm_bound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cn cL : ℝ) (h : flipTwoThree.admF2 Fm)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, NumsL (Fm.D x i) (Fm.L x i) Cn cL) :
    placeRankTwoOne.ThetaNormFamily Fm := by sorry
