-- Prove2me | Theorems.hex_4d.hex_19.Thm_Formalism_MainNotions_DIV_CutKapD_plusSum
-- name    : Formalism.MainNotions.DIV.CutKapD.plusSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:44.334813+00:00
-- url     : https://prove2.me/theorems/4d19bfb5-7b09-56b4-9568-b0fe0fe8a22d
-- title:
--   Cut Kap D: plus Sum
-- statement:
--   The Cut Kap D construction uses the plus Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L24-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/CutKapD.lean#L24-L50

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

theorem Formalism.MainNotions.DIV.CutKapD.plusSum (k m t j : ℕ) (hk : 1 ≤ k) (hj : j ≤ m) (v : Fin (k - 1) → ℚ) (b : Fin m → ℚ) (e : ℚ) :
    ∑ i : Fin (k + j - 1), aPlusC k m t j v b e i =
      (∑ i : Fin (k - 1), v i) - (∑ x ∈ range j, bbF m b x) +
        ((k + j - 1 : ℕ) : ℚ) * e - ((k + j - 1 : ℕ) : ℚ) * (((k + j - 1 : ℕ) : ℚ) + t) / 2 := by sorry
