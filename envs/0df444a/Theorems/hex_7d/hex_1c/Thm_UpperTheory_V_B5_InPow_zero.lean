-- Prove2me | Theorems.hex_7d.hex_1c.Thm_UpperTheory_V_B5_InPow_zero
-- name    : UpperTheory.V.B5.InPow.zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:58:26.248843+00:00
-- url     : https://prove2.me/theorems/7d1cac33-fe90-4a0c-b2e1-5c6c24b4d987
-- title:
--   In Pow: zero
-- statement:
--   The In Pow construction uses the zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L149-L150

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4

theorem UpperTheory.V.B5.InPow.zero (l : ℕ) [Fact l.Prime] (t : ℕ) : InPow l t 0 := by sorry
