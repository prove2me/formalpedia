-- Prove2me | Theorems.hex_b4.hex_f9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_natCast_coprime
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.natCast_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:32.44985+00:00
-- url     : https://prove2.me/theorems/b4f9fb73-2fed-4261-bfb3-f9f75100c63b
-- title:
--   Lem GA: nat Cast coprime
-- statement:
--   The Lem GA construction uses the nat Cast coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L27-L45

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.natCast_coprime (l : ℕ) (hvl : v (l : LL) = 1) (n : ℕ) (hn : Nat.Coprime n l) :
    v (n : LL) = 0 := by sorry
