-- Prove2me | Theorems.hex_51.hex_37.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_le_div_sub_one__e77ecab7301d
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_le_div_sub_one__e77ecab7301d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:07.729166+00:00
-- url     : https://prove2.me/theorems/51379e63-eca0-4b0e-bbcb-db7a32089cdf
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series padic Val Nat factorial le div sub one  e77ecab7301d: P2 M Formalism Main Notions N Frobenius Power Series padic Val Nat factorial le div sub one
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series padic Val Nat factorial le div sub one  e77ecab7301d construction uses the P2 M Formalism Main Notions N Frobenius Power Series padic Val Nat factorial le div sub one  e77ecab7301d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L21-L35

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_le_div_sub_one__e77ecab7301d (l : ℕ) [hp : Fact l.Prime] (n : ℕ) :
    (padicValNat l n.factorial : ℝ) ≤ n / ((l : ℝ) - 1) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«padicValNat_factorial_le_div_sub_one'» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_padicValNat_factorial_le_div_sub_one__e77ecab7301d
