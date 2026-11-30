-- Prove2me | Theorems.hex_89.hex_62.Thm_Formalism_MainNotions_DIV_CutKapD_aff2
-- name    : Formalism.MainNotions.DIV.CutKapD.aff2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:40.497277+00:00
-- url     : https://prove2.me/theorems/8962b7d6-612b-5e3d-b3c0-17775a85dd4b
-- title:
--   Cut Kap D: aff2
-- statement:
--   The Cut Kap D construction uses the aff2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L17-L22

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

theorem Formalism.MainNotions.DIV.CutKapD.aff2 (e T : ℚ) : ∀ n : ℕ, ∑ c ∈ range n, (-e - (T + 1 + 2 * (c : ℚ)) / 2) =
    -(n * e) - n * (n + T) / 2 := by sorry
