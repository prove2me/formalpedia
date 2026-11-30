-- Prove2me | Theorems.hex_a0.hex_e4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_oldest_lt_n0
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.oldest_lt_n0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:32:38.821402+00:00
-- url     : https://prove2.me/theorems/a0e4e98f-723f-5a70-a12b-310189ea24c5
-- title:
--   T: oldest lt n0
-- statement:
--   The T construction uses the oldest lt n0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypicalPathOrdersSmall.lean#L75-L88

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.oldest_lt_n0 {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}
    (H : HypT N n0 r K LL B od bb a La p) (i : Fin N) (hi : r ≤ i.val) : (od i).val < n0 := by sorry
