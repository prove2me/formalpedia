-- Prove2me | Theorems.hex_b1.hex_32.Thm_UpperTheory_Reformulated_B_CharpolyPowersRatios_charpoly_pow
-- name    : UpperTheory.Reformulated.B.CharpolyPowersRatios.charpoly_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:25.035281+00:00
-- url     : https://prove2.me/theorems/b1327507-43f1-4c62-9a34-7bfafbe48234
-- title:
--   Charpoly Powers Ratios: charpoly pow
-- statement:
--   The Charpoly Powers Ratios construction uses the charpoly pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharpolyPowersRatios.lean#L7-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharpolyPowersRatios.lean#L7-L42

import Mathlib
import Definitions.hex_de.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharpolyPowersRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CharpolyPowersRatios.charpoly_pow :
    ∀ {K : Type} [inst : Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (a : Fin n → Kˣ),
      M.charpoly = ∏ i : Fin n, (Polynomial.X - (Polynomial.C : K → Polynomial K) (↑(a i) : K)) →
        UpperTheory.Reformulated.B.CharpolyPowersRatios.FreeRatios a →
          ∀ (d : ℕ),
            (0 : ℕ) < d →
              (M ^ d).charpoly = ∏ i : Fin n, (Polynomial.X - (Polynomial.C : K → Polynomial K) ((↑(a i) : K) ^ d)) := by sorry
