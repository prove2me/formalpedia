-- Prove2me | Theorems.hex_9f.hex_4a.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_exists_prim
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.exists_prim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:30.385708+00:00
-- url     : https://prove2.me/theorems/9f4a461e-488b-4907-879b-125344cf0e76
-- title:
--   Concrete Dictionary Lemmas: exists prim
-- statement:
--   The Concrete Dictionary Lemmas construction uses the exists prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L126-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean#L126-L135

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

theorem Formalism.IrreducibleCountingLemmas.WindowSums.ConcreteDictionaryLemmas.exists_prim (e s : ℕ) (h : e * s = l - 1) : ∃ ω : ℤ_[l], IsPrimitiveRoot ω s := by sorry
