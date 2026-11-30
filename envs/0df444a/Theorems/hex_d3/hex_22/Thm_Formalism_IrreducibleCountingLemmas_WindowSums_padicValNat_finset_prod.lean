-- Prove2me | Theorems.hex_d3.hex_22.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_padicValNat_finset_prod
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.padicValNat_finset_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:32:17.367699+00:00
-- url     : https://prove2.me/theorems/d322141a-630d-4a2f-9172-639fda18d7cd
-- title:
--   Window Sums: padic Val Nat finset prod
-- statement:
--   The Window Sums construction uses the padic Val Nat finset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/PadicValCardGL.lean#L5-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/PadicValCardGL.lean#L5-L14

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

theorem Formalism.IrreducibleCountingLemmas.WindowSums.padicValNat_finset_prod {ι : Type} (p : ℕ) [Fact p.Prime] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) : padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by sorry
