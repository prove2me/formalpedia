-- Prove2me | Theorems.hex_4e.hex_62.Thm_UpperTheory_Reformulated_B_DiagonalizeThreeByThree_diagonalize_three_by_three_split
-- name    : UpperTheory.Reformulated.B.DiagonalizeThreeByThree.diagonalize_three_by_three_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:30.480961+00:00
-- url     : https://prove2.me/theorems/4e628b24-7402-482a-98d4-a94821711788
-- title:
--   Diagonalize Three By Three: diagonalize three by three split
-- statement:
--   The Diagonalize Three By Three construction uses the diagonalize three by three split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalizeThreeByThree.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiagonalizeThreeByThree.lean#L3-L31

import Mathlib
import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalizeThreeByThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DiagonalizeThreeByThree.diagonalize_three_by_three_split :
    ∀ {K : Type} [inst : Field K] (d : Fin (3 : ℕ) → K),
    Function.Injective d →
      ∀ (M : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) K),
        M.charpoly = ∏ a : Fin (3 : ℕ), (Polynomial.X - (Polynomial.C : K → Polynomial K) (d a)) →
          ∃ (h : GL (Fin (3 : ℕ)) K),
            (↑h⁻¹ : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) K) * M * (↑h : Matrix (Fin (3 : ℕ)) (Fin (3 : ℕ)) K) =
              Matrix.diagonal d := by sorry
