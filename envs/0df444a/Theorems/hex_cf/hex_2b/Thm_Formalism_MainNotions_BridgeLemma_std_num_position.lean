-- Prove2me | Theorems.hex_cf.hex_2b.Thm_Formalism_MainNotions_BridgeLemma_std_num_position
-- name    : Formalism.MainNotions.BridgeLemma.std_num_position
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:24.384487+00:00
-- url     : https://prove2.me/theorems/cf2b013a-6e42-526e-bde1-7b1315b687ed
-- title:
--   Bridge Lemma: std num position
-- statement:
--   The Bridge Lemma construction uses the std num position property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L532-L554
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L532-L554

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

theorem Formalism.MainNotions.BridgeLemma.std_num_position (Cs m k r De : ℝ) (hm8 : 8 ≤ m) (hk8 : 8 * m ^ 2 ≤ k) (hs : 128 * |Cs| ≤ m)
    (hr : 2 * r + 2 = m) (hDel : k ^ 2 ≤ De) :
    2 * (Cs * (r + 1) ^ 2) + 1 ≤ 3 * De ∧ 4 ≤ De ∧ Cs * (r + 1) ^ 2 ≤ De - 4 := by sorry
