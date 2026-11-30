-- Prove2me | Theorems.hex_66.hex_95.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_subY_X_mid
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.subY_X_mid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:12:58.312402+00:00
-- url     : https://prove2.me/theorems/6695066e-55ec-5315-b0a7-f80f37b96433
-- title:
--   QB: sub Y X mid
-- statement:
--   The QB construction uses the sub Y X mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L59-L61

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.QB.subY_X_mid (A : Type) [CommRing A] (r : ℕ) (a : Fin (r + 1 + 1)) (j : Fin r) :
    subY A r (X (a, midI r j)) = ∑ i : Fin r, C (X (i, j)) * X (a, midI r i) := by sorry
