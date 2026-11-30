-- Prove2me | Theorems.hex_7e.hex_cb.Thm_Formalism_MainNotions_BridgeLemma_std_num_bv
-- name    : Formalism.MainNotions.BridgeLemma.std_num_bv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:18.579642+00:00
-- url     : https://prove2.me/theorems/7ecbd42b-b267-5e4c-97be-ed4257bb71d1
-- title:
--   Bridge Lemma: std num bv
-- statement:
--   The Bridge Lemma construction uses the std num bv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L495-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L495-L507

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants

theorem Formalism.MainNotions.BridgeLemma.std_num_bv (Cs m k n : ℝ) (hm8 : 8 ≤ m) (hmk : m ≤ k) (hs : 128 * |Cs| ≤ m) (hn0 : 0 ≤ n)
    (hn2k : n ≤ 2 * k) : Cs * n ^ 7 ≤ k ^ 8 := by sorry
