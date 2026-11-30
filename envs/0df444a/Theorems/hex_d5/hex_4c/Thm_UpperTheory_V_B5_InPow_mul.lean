-- Prove2me | Theorems.hex_d5.hex_4c.Thm_UpperTheory_V_B5_InPow_mul
-- name    : UpperTheory.V.B5.InPow.mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:10.440634+00:00
-- url     : https://prove2.me/theorems/d54ca4ba-8c8e-46f7-9bde-98e6417270d1
-- title:
--   In Pow: mul
-- statement:
--   The In Pow construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L155-L156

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

theorem UpperTheory.V.B5.InPow.mul {l : ℕ} [Fact l.Prime] {t : ℕ} {x y : ℚ} (hx : x ∈ Zl l) (hy : InPow l t y) : InPow l t (x * y) := by sorry
