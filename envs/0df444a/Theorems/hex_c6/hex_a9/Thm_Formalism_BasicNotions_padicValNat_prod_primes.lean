-- Prove2me | Theorems.hex_c6.hex_a9.Thm_Formalism_BasicNotions_padicValNat_prod_primes
-- name    : Formalism.BasicNotions.padicValNat_prod_primes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:24.448756+00:00
-- url     : https://prove2.me/theorems/c6a9d49c-21fe-55b2-83ca-791c9576c1ae
-- title:
--   Basic Notions: padic Val Nat prod primes
-- statement:
--   The Basic Notions construction uses the padic Val Nat prod primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L14-L30

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)

theorem Formalism.BasicNotions.padicValNat_prod_primes (p : ℕ) (hp : p.Prime) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ) :
    padicValNat p (∏ q ∈ S, q ^ e q) = if p ∈ S then e p else 0 := by sorry
