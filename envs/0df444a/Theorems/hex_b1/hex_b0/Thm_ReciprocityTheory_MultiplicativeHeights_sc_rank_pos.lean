-- Prove2me | Theorems.hex_b1.hex_b0.Thm_ReciprocityTheory_MultiplicativeHeights_sc_rank_pos
-- name    : ReciprocityTheory.MultiplicativeHeights.sc_rank_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:04:54.701811+00:00
-- url     : https://prove2.me/theorems/b1b0e461-8798-43a2-afb8-000918801d6f
-- title:
--   Multiplicative Heights: sc rank pos
-- statement:
--   The Multiplicative Heights construction uses the sc rank pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiContractC.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiContractC.lean#L96-L102

import Definitions.hex_33.hex_a9.Def_ReciprocityTheory_SemistableReduction_LatSemiSt
import Definitions.hex_8a.hex_6e.Def_Lemmata_GeneralBFactSecond_Imports
import Definitions.hex_58.hex_7e.Def_ReciprocityTheory_SemistableReduction_SemiContractC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField Module

theorem ReciprocityTheory.MultiplicativeHeights.sc_rank_pos {K : Type} [Field K] [NumberField K] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) K) (hN : N ≠ 0) : 0 < finrank K (LinearMap.range N.mulVecLin) := by sorry
