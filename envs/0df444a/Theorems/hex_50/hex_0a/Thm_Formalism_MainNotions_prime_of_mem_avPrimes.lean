-- Prove2me | Theorems.hex_50.hex_0a.Thm_Formalism_MainNotions_prime_of_mem_avPrimes
-- name    : Formalism.MainNotions.prime_of_mem_avPrimes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:08:31.682499+00:00
-- url     : https://prove2.me/theorems/500a11a5-551a-571d-b252-ef4a85e43fec
-- title:
--   Main Notions: prime of mem av Primes
-- statement:
--   The Main Notions construction uses the prime of mem av Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L149-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L149-L169

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions

theorem Formalism.MainNotions.prime_of_mem_avPrimes {D : D7} {q : ℕ} (hq : q ∈ avPrimes D) : q.Prime := by sorry
