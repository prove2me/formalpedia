-- Prove2me | Theorems.hex_c6.hex_0a.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_X_none
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_subY_X_none
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:13:14.483838+00:00
-- url     : https://prove2.me/theorems/c60a6439-e092-52e8-ac5c-e098f827ee4a
-- title:
--   Pf: qa sub Y X none
-- statement:
--   The Pf construction uses the qa sub Y X none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L19-L23

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A : Type} [CommRing A] {r : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.qa_subY_X_none (v : Fin (r + 1 + 1) × Fin (r + 1 + 1)) (h : midOf v.2 = none) :
    subY A r (X v) = X v := by sorry
