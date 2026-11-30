-- Prove2me | Theorems.hex_a7.hex_76.Thm_Formalism_MainNotions_DIV_CutKapD_aff
-- name    : Formalism.MainNotions.DIV.CutKapD.aff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:30.125849+00:00
-- url     : https://prove2.me/theorems/a776bd35-3710-5878-844d-8aa90c03732c
-- title:
--   Cut Kap D: aff
-- statement:
--   The Cut Kap D construction uses the aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L10-L15

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_KapDLemmaBridge
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutKapD
open Finset ConditionalKappaBounds.KapD

theorem Formalism.MainNotions.DIV.CutKapD.aff (e X Y : ℚ) : ∀ n : ℕ, ∑ i ∈ range n, (e - (X - 1 - 2 * (i : ℚ)) / 2 - Y / 2) =
    n * e - n * (X - 1) / 2 + n * (n - 1) / 2 - n * Y / 2 := by sorry
