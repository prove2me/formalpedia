-- Prove2me | Theorems.hex_8c.hex_9c.Thm_LateralTheory_EtaleFoundations_cc_cup_eq_of_twPair
-- name    : LateralTheory.EtaleFoundations.cc_cup_eq_of_twPair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:53.987051+00:00
-- url     : https://prove2.me/theorems/8c9cca0f-8a05-5b4a-86e9-c786903f1cc0
-- title:
--   Etale Foundations: cc cup eq of tw Pair
-- statement:
--   The Etale Foundations construction uses the cc cup eq of tw Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistedCupGradedCommOfFlipAndUniquePairing.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistedCupGradedCommOfFlipAndUniquePairing.lean#L19-L27

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_ca.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupProductGradedCommutative
import Definitions.hex_2c.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupGradedCommOfFlipAndUniquePairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.cc_cup_eq_of_twPair (htw : LateralTheory.EtaleFoundations.cc_twpair) (q : ℕ) [NeZero q] (E : Spc) {n m i j : ℤ}
    (a : Ht q E n i) (b : Ht q E m j) (k : ℤ) (hk : j + i = k)
    (ν : Pair (res _ (tw q j)) (res _ (tw q i)) (res _ (tw q k))) (hν : IsTwPair ν) (w : ℤ) (hw : m + n = w) :
    ν.cup E hw b a = (cup q b a).cast hw hk := by sorry
