-- Prove2me | Theorems.hex_64.hex_79.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_subst_prod
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.subst_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:32:55.805232+00:00
-- url     : https://prove2.me/theorems/647976e7-251d-4138-801c-0a5fb1361bde
-- title:
--   Concrete Dictionary Lemmas: subst prod
-- statement:
--   The Concrete Dictionary Lemmas construction uses the subst prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L170-L172

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas
open PowerSeries
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.subst_prod {ι : Type*} (h : PowerSeries ℤ_[l]) (hs : HasSubst h) (t : Finset ι)
    (f : ι → PowerSeries ℤ_[l]) : subst h (∏ i ∈ t, f i) = ∏ i ∈ t, subst h (f i) := by sorry
