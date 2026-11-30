-- Prove2me | Theorems.hex_a8.hex_76.Thm_Formalism_L2_NR_reverse_prod_X_sub_C
-- name    : Formalism.L2.NR.reverse_prod_X_sub_C
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:07.716824+00:00
-- url     : https://prove2.me/theorems/a8766868-ea37-4b62-98b3-b3ea77d8fd95
-- title:
--   NR: reverse prod X sub C
-- statement:
--   The NR construction uses the reverse prod X sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L77-L83

import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.NR
variable {K : Type} [Field K]

theorem Formalism.L2.NR.reverse_prod_X_sub_C (s : Multiset K) :
    (s.map fun μ => X - C μ).prod.reverse = (s.map fun μ => 1 - C μ * X).prod := by sorry
