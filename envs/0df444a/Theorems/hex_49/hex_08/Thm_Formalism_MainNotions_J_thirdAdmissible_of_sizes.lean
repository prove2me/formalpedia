-- Prove2me | Theorems.hex_49.hex_08.Thm_Formalism_MainNotions_J_thirdAdmissible_of_sizes
-- name    : Formalism.MainNotions.J.thirdAdmissible_of_sizes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:13:50.786402+00:00
-- url     : https://prove2.me/theorems/490805f6-ec80-5e27-9410-dcc3779ec6b7
-- title:
--   J: third Admissible of sizes
-- statement:
--   The J construction uses the third Admissible of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L304-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L304-L311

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

theorem Formalism.MainNotions.J.thirdAdmissible_of_sizes (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : placeRankTwoOne.Loc D X) (Cn C1 cL CG Cs : ℝ)
    (hs : flipTwoThree.ThetaSupremumBound D) (h1 : flipTwoThree.Conclusion1 D Cn C1 large₂.sc.x) (hT : SupTie D X Lc) (hS : SupSize D large₂ Cs)
    (hN : NumsL D large₂ Cn cL) (hCl : ∀ u, flipTwoThree.ClsTie D u) (hG : FactDGam D CG)
    (hv : 0 ≤ D.host.v) (hCs : 0 ≤ Cs) (hcL : 1 ≤ cL) (hCG : 0 ≤ CG) :
    placeRankTwoOne.adm3 D large₂ X Lc (max Cs (max (max C1 0 * cL) (2 * CG))) := by sorry
