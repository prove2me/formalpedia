-- Prove2me | Theorems.hex_62.hex_91.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_subY_X_some
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_subY_X_some
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:13:12.883077+00:00
-- url     : https://prove2.me/theorems/62918f53-9188-5296-ab49-5d9bc6192411
-- title:
--   Pf: qa sub Y X some
-- statement:
--   The Pf construction uses the qa sub Y X some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/QaWeightRowInd.lean#L13-L17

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

theorem Formalism.MainNotions.flipOneThree.Pf.qa_subY_X_some (v : Fin (r + 1 + 1) × Fin (r + 1 + 1)) (j : Fin r) (h : midOf v.2 = some j) :
    subY A r (X v) = ∑ i : Fin r, C (X (i, j)) * X (v.1, midI r i) := by sorry
