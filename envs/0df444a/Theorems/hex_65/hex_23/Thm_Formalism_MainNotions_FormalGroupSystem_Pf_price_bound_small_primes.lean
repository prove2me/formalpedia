-- Prove2me | Theorems.hex_65.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_price_bound_small_primes
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.price_bound_small_primes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:02.225642+00:00
-- url     : https://prove2.me/theorems/6523c493-ae35-5f6d-9c35-2132c865dcab
-- title:
--   Pf: price bound small primes
-- statement:
--   The Pf construction uses the price bound small primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PriceLinearCombinationLe.lean#L89-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PriceLinearCombinationLe.lean#L89-L141

import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
open Classical

theorem Formalism.MainNotions.FormalGroupSystem.Pf.price_bound_small_primes : PriceBoundSmallPrimes := by sorry
