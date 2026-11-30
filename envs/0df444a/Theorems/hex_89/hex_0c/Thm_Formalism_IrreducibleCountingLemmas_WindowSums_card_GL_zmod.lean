-- Prove2me | Theorems.hex_89.hex_0c.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_card_GL_zmod
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.card_GL_zmod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:31:46.190895+00:00
-- url     : https://prove2.me/theorems/890ca38f-fe30-5de4-b626-ae383ed14756
-- title:
--   Window Sums: card GL zmod
-- statement:
--   The Window Sums construction uses the card GL zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/PadicValCardGL.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/PadicValCardGL.lean#L52-L57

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

theorem Formalism.IrreducibleCountingLemmas.WindowSums.card_GL_zmod (q r : ℕ) [Fact q.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin r) (ZMod q)) =
      ∏ i ∈ Finset.range r, (q ^ r - q ^ i) := by sorry
