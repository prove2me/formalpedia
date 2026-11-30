-- Prove2me | Theorems.hex_bc.hex_bd.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_sum_one_add_val
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.sum_one_add_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:32:34.553634+00:00
-- url     : https://prove2.me/theorems/bcbd3da2-5462-4fa3-a4d2-13160eeb7409
-- title:
--   Window Sums: sum one add val
-- statement:
--   The Window Sums construction uses the sum one add val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/LiftingTheExponent.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/LiftingTheExponent.lean#L5-L13

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums

theorem Formalism.IrreducibleCountingLemmas.WindowSums.sum_one_add_val (l : ℕ) [Fact l.Prime] (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 + padicValNat l (i + 1)) = n + padicValNat l n.factorial := by sorry
