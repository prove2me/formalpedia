-- Prove2me | Theorems.hex_c1.hex_4d.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_mAH_subY_none
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.mAH_subY_none
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:23.477052+00:00
-- url     : https://prove2.me/theorems/c14d4d46-4a92-5240-89eb-cc29cf50dc4c
-- title:
--   QB: m AH sub Y none
-- statement:
--   The QB construction uses the m AH sub Y none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L96-L99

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

theorem Formalism.MainNotions.flipOneThree.Pf.QB.mAH_subY_none {A S : Type} [CommRing A] [CommRing S] [Algebra A S] (r : ℕ)
    (f : MvPolynomial (Fin r × Fin r) A →ₐ[A] S) (a t : Fin (r + 1 + 1)) (h : midOf t = none) :
    mapAlgHom f (subY A r (X (a, t))) = X (a, t) := by sorry
