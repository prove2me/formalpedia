-- Prove2me | Theorems.hex_58.hex_c7.Thm_Noncomputability_Sofic_sofic_hardness
-- name    : Noncomputability.Sofic.sofic_hardness
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:08:05.557625+00:00
-- url     : https://prove2.me/theorems/58c74d1b-d093-5df5-813f-9b81a970f090
-- title:
--   Halting and the sofic value of a subgroup test
-- statement:
--   A subgroup test gives a finite list of weighted Boolean challenges about membership of words in a subgroup of a finitely generated free group. Each finite action supplies a random subgroup by taking the stabilizer of a uniform point. Write $\operatorname{val}_{\rm sof}(T)$ for the supremum of the acceptance probability over all nonempty finite actions.
--
--   There is a total computable map from program codes $c$ to subgroup tests $T_c$ such that
--
--   $$
--   c\text{ halts on input }0
--   \quad\Longleftrightarrow\quad
--   \operatorname{val}_{\rm sof}(T_c)=1.
--   $$
--
--   Only strict inequality in the nonhalting case is needed for the entropy reduction. The statement requires neither a uniform gap nor attainment of the supremum.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section III, lines 535–554. The associated subgroup test and the tailored game reduction are due to the MIPRE formalization by Thomas Vidick and collaborators. The local version uses revision 5926bdff5db621f44682a101007ef2fe3ae8d970. See https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Sofic/MainII.lean.

import Definitions.hex_be.hex_df.Def_NCSubgroupTest
import Mathlib.Computability.Halting
open SubgroupTestValue Nat.Partrec

theorem Noncomputability.Sofic.sofic_hardness :
    ∃ T : Code → SubgroupTestData, Computable T ∧
      ∀ c, (c.eval 0).Dom ↔ (T c).valSof = 1 := by sorry
