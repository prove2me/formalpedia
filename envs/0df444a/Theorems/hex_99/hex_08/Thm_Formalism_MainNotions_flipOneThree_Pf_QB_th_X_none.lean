-- Prove2me | Theorems.hex_99.hex_08.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_th_X_none
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.th_X_none
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:20:34.278391+00:00
-- url     : https://prove2.me/theorems/99083154-4638-51ec-bdc6-985108b45589
-- title:
--   QB: th X none
-- statement:
--   The QB construction uses the th X none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionEmbedding.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionEmbedding.lean#L28-L30

import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
import Definitions.hex_36.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionEmbedding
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

theorem Formalism.MainNotions.flipOneThree.Pf.QB.th_X_none (K : Type) [Field K] (r : ℕ) (b : Bool) (a t : Fin (r + 1 + 1)) (h : midOf t = none) :
    th K r b (X (a, t)) = X (a, t) := by sorry
