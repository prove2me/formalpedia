-- Prove2me | Theorems.hex_75.hex_f3.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_two_mul_val_factorial_le
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.two_mul_val_factorial_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:31:21.06691+00:00
-- url     : https://prove2.me/theorems/75f3f9e7-6350-4ae9-b9c0-dc31b278aee4
-- title:
--   Window Sums: two mul val factorial le
-- statement:
--   The Window Sums construction uses the two mul val factorial le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/LiftingTheExponent.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/LiftingTheExponent.lean#L15-L22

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

theorem Formalism.IrreducibleCountingLemmas.WindowSums.two_mul_val_factorial_le (l : ℕ) [hl : Fact l.Prime] (h2 : l ≠ 2) (n : ℕ) :
    2 * padicValNat l n.factorial ≤ n := by sorry
