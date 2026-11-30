-- Prove2me | Theorems.hex_b0.hex_79.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_padicValNat_prod_pow_sub
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.padicValNat_prod_pow_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:32:20.037084+00:00
-- url     : https://prove2.me/theorems/b07901ea-2e07-4262-bd13-f465b9cd8fdf
-- title:
--   Window Sums: padic Val Nat prod pow sub
-- statement:
--   The Window Sums construction uses the padic Val Nat prod pow sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/PadicValCardGL.lean#L24-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/PadicValCardGL.lean#L24-L50

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_d9.hex_cd.Def_Formalism_PadicSubsetSums_StableGradedCounts_PadicValCardGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums

theorem Formalism.IrreducibleCountingLemmas.WindowSums.padicValNat_prod_pow_sub (g q r : ℕ) [Fact g.Prime] (hq : 2 ≤ q) :
    padicValNat g (∏ i ∈ Finset.range r, (q ^ r - q ^ i)) =
      (∑ i ∈ Finset.range r, i) * padicValNat g q +
        ∑ a ∈ Finset.Icc 1 r, padicValNat g (q ^ a - 1) := by sorry
