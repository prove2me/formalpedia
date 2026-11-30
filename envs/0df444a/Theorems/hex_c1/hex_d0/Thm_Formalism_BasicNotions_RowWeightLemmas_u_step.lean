-- Prove2me | Theorems.hex_c1.hex_d0.Thm_Formalism_BasicNotions_RowWeightLemmas_u_step
-- name    : Formalism.BasicNotions.RowWeightLemmas.u_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:48.823946+00:00
-- url     : https://prove2.me/theorems/c1d00129-bb31-5bd3-9efb-2e296c432639
-- title:
--   Row Weight Lemmas: u step
-- statement:
--   The Row Weight Lemmas construction uses the u step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L57-L69

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas

theorem Formalism.BasicNotions.RowWeightLemmas.u_step {R : Ranks} (P : HCParam R) (r : ℕ) (h : r + 1 < R.k) :
    1 ≤ P.u ⟨r, by omega⟩ - P.u ⟨r + 1, h⟩ := by sorry
