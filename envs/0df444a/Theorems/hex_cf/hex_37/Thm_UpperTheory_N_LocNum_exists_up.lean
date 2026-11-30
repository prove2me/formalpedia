-- Prove2me | Theorems.hex_cf.hex_37.Thm_UpperTheory_N_LocNum_exists_up
-- name    : UpperTheory.N.LocNum.exists_up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:07.75748+00:00
-- url     : https://prove2.me/theorems/cf37dbf9-63d2-4a77-8990-f13e573c63ad
-- title:
--   Loc Num: exists up
-- statement:
--   The Loc Num construction uses the exists up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocNum.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocNum.lean#L121-L125

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.LocNum
open Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem UpperTheory.N.LocNum.exists_up {l : ℕ} [Fact l.Prime] {N : ℕ} {K LL : FinExt l} (hC : Cyc N K LL) :
    ∃ K' : FinExt l, K.1 ≤ K'.1 ∧ Good K' (sN l N) LL ∧ Ks K' (sN l N) = K'.1 ∧ (GK K').Normal ∧
      padicValNat l (Module.finrank ℚ_[l] ↥K'.1 / Module.finrank ℚ_[l] ↥K.1) ≤ Nat.log l N + 1 := by sorry
