-- Prove2me | Theorems.hex_75.hex_ba.Thm_Formalism_MainNotions_J_thirdAdmissible_of_sup
-- name    : Formalism.MainNotions.J.thirdAdmissible_of_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:13:48.668301+00:00
-- url     : https://prove2.me/theorems/75ba487d-3111-5774-87c7-93c02b2c04b4
-- title:
--   J: third Admissible of sup
-- statement:
--   The J construction uses the third Admissible of sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L225-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L225-L292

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

theorem Formalism.MainNotions.J.thirdAdmissible_of_sup (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : placeRankTwoOne.Loc D X) (Cn C1 cL CG C : ℝ)
    (h1 : flipTwoThree.Conclusion1 D Cn C1 large₂.sc.x) (hN : NumsL D large₂ Cn cL) (hCl : ∀ u, flipTwoThree.ClsTie D u)
    (hG : FactDGam D CG) (hsup : placeRankTwoOne.ThetaSupBound D large₂ X Lc C)
    (hcL : 1 ≤ cL) (hCG : 0 ≤ CG) (hC : max C1 0 * cL ≤ C) (hC' : 2 * CG ≤ C) :
    placeRankTwoOne.adm3 D large₂ X Lc C := by sorry
