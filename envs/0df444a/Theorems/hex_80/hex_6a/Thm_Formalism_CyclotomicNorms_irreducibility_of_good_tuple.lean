-- Prove2me | Theorems.hex_80.hex_6a.Thm_Formalism_CyclotomicNorms_irreducibility_of_good_tuple
-- name    : Formalism.CyclotomicNorms.irreducibility_of_good_tuple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T13:37:07.441912+00:00
-- url     : https://prove2.me/theorems/806a73fb-8c95-4ee5-b77b-bab7f69318bf
-- title:
--   Cyclotomic Norms: irreducibility of good tuple
-- statement:
--   The Cyclotomic Norms construction uses the irreducibility of good tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/IrreducibilityOfGoodTuple.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/IrreducibilityOfGoodTuple.lean#L19-L19

import Definitions.hex_98.hex_df.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_Newton
import Definitions.hex_5f.hex_26.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_SubstitutionBound
import Definitions.hex_fa.hex_da.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_SpanQuadraticOfImage
import Definitions.hex_33.hex_aa.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_Central
import Definitions.hex_b6.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_Cycles
import Definitions.hex_0b.hex_ce.Def_Formalism_TameInertiaTowers_FinalGroup
import Definitions.hex_03.hex_b6.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_Jordan
import Definitions.hex_a0.hex_14.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_RestrictionOfBlocksAndJordan
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_9f.hex_9a.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_IrreducibilityOfRestriction
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CyclotomicNorms

theorem Formalism.CyclotomicNorms.irreducibility_of_good_tuple : IrreducibilityCriterion := by sorry
