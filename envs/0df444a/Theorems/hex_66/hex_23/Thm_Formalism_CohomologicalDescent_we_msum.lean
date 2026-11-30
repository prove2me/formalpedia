-- Prove2me | Theorems.hex_66.hex_23.Thm_Formalism_CohomologicalDescent_we_msum
-- name    : Formalism.CohomologicalDescent.we_msum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T22:29:59.513575+00:00
-- url     : https://prove2.me/theorems/6623ae46-3970-44e1-ba91-7e4d73798ff7
-- title:
--   Cohomological Descent: we msum
-- statement:
--   The Cohomological Descent construction uses the we msum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/WeightExchangeBoundHolds.lean#L12-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/WeightExchangeBoundHolds.lean#L12-L58

import Mathlib
import Definitions.hex_1f.hex_dd.Def_Formalism_PieriBlockIdeals_Statement
import Definitions.hex_0f.hex_96.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightExchangeBoundHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent
open Classical

theorem Formalism.CohomologicalDescent.we_msum (Y A Bm X : Multiset ℤ) (lo hi : ℤ) (hYA : Y ≤ A) (hA : A = Bm + X)
    (hc : Multiset.card Y = Multiset.card Bm) (hin : ∀ a ∈ A, lo ≤ a ∧ a ≤ hi) :
    |Bm.sum - Y.sum| ≤ (Multiset.card X : ℤ) * (hi - lo) := by sorry
