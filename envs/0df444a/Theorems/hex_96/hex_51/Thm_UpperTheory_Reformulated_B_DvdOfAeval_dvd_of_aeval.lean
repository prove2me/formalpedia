-- Prove2me | Theorems.hex_96.hex_51.Thm_UpperTheory_Reformulated_B_DvdOfAeval_dvd_of_aeval
-- name    : UpperTheory.Reformulated.B.DvdOfAeval.dvd_of_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:18.049573+00:00
-- url     : https://prove2.me/theorems/96512e21-b17b-5138-9d07-0a88e157e4d7
-- title:
--   Dvd Of Aeval: dvd of aeval
-- statement:
--   The Dvd Of Aeval construction uses the dvd of aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DvdOfAeval.lean#L4-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DvdOfAeval.lean#L4-L42

import Mathlib
import Definitions.hex_df.hex_86.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DvdOfAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Polynomial

theorem UpperTheory.Reformulated.B.DvdOfAeval.dvd_of_aeval :
    ∀ {K : Type} [inst : Field K] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) K),
    g.charpoly.Separable →
      ∀ (p : Polynomial K),
        (Polynomial.aeval g : Polynomial K → Matrix (Fin n) (Fin n) K) p = (0 : Matrix (Fin n) (Fin n) K) →
          g.charpoly ∣ p := by sorry
