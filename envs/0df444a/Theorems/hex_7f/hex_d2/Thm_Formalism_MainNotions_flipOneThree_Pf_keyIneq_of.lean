-- Prove2me | Theorems.hex_7f.hex_d2.Thm_Formalism_MainNotions_flipOneThree_Pf_keyIneq_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.keyIneq_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:00:22.792133+00:00
-- url     : https://prove2.me/theorems/7fd22a15-d69a-56f8-b654-38e7ebf70e81
-- title:
--   Pf: key Ineq of
-- statement:
--   The Pf construction uses the key Ineq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L169-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L169-L285

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.keyIneq_of (D : Formalism.BasicNotions.D7) (K : Cst) (hA : K.admitted D) (h61a : RhoSumLowerBoundEdge) (h60ab : RhoUpperBoundSmallDepth) (hE : RestEdge)
    (hD : RestDims) (X : Dat) (hF : FixedWeightNumericalFacts K X) (R : RS X.p X.n') : KeyIneq K X R := by sorry
