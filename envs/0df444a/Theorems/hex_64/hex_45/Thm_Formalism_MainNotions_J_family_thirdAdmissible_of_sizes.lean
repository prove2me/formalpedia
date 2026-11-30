-- Prove2me | Theorems.hex_64.hex_45.Thm_Formalism_MainNotions_J_family_thirdAdmissible_of_sizes
-- name    : Formalism.MainNotions.J.family_thirdAdmissible_of_sizes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:19.595237+00:00
-- url     : https://prove2.me/theorems/644545b2-f318-5e53-af4d-562726bebfb6
-- title:
--   J: family third Admissible of sizes
-- statement:
--   The J construction uses the family third Admissible of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L313-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L313-L329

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

theorem Formalism.MainNotions.J.family_thirdAdmissible_of_sizes {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (XF : placeRankTwoOne.LocF Fm) (Cn cL CG Cs : ℝ)
    (hs : flipTwoThree.FamilySupremumBound Fm) (h1 : flipTwoThree.ConclusionF1 Fm) (hCs : 0 ≤ Cs) (hcL : 1 ≤ cL) (hCG : 0 ≤ CG)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), 0 ≤ (Fm.D x i).host.v ∧ NumsL (Fm.D x i) (Fm.L x i) Cn cL ∧
      (∀ u, flipTwoThree.ClsTie (Fm.D x i) u) ∧ FactDGam (Fm.D x i) CG ∧ SupTie (Fm.D x i) (Fm.X x i) (XF x hx i) ∧
      SupSize (Fm.D x i) (Fm.L x i) Cs) :
    placeRankTwoOne.admF3 Fm XF := by sorry
