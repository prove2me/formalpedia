-- Prove2me | Theorems.hex_7a.hex_b1.Thm_Formalism_MainNotions_DIV_CutKapD_minusSum
-- name    : Formalism.MainNotions.DIV.CutKapD.minusSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:44.595794+00:00
-- url     : https://prove2.me/theorems/7ab1f065-8afa-559e-ada6-3e491ad5b1d6
-- title:
--   Cut Kap D: minus Sum
-- statement:
--   The Cut Kap D construction uses the minus Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L52-L60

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

theorem Formalism.MainNotions.DIV.CutKapD.minusSum (m t j : ℕ) (b : Fin m → ℚ) (e : ℚ) :
    ∑ c : Fin (m - j), aMinusC m t j b e c =
      (∑ c ∈ range (m - j), bbF m b (j + c)) - ((m - j : ℕ) : ℚ) * e -
        ((m - j : ℕ) : ℚ) * (((m - j : ℕ) : ℚ) + t) / 2 := by sorry
