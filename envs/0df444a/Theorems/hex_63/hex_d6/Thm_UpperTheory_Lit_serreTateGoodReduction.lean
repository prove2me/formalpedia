-- Prove2me | Theorems.hex_63.hex_d6.Thm_UpperTheory_Lit_serreTateGoodReduction
-- name    : UpperTheory.Lit.serreTateGoodReduction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:55:55.418155+00:00
-- url     : https://prove2.me/theorems/63d6c905-6e13-5847-b7ae-7b64c41f3d92
-- title:
--   Lit: serre Tate Good Reduction
-- statement:
--   The Lit construction uses the serre Tate Good Reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/SerreTate.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/SerreTate.lean#L15-L16

import Mathlib
import Definitions.hex_84.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_NeronOggShafarevich
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_CMGood
import Definitions.hex_5e.hex_ac.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_SerreTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit

theorem UpperTheory.Lit.serreTateGoodReduction : GlobalTheory.Published.SerreTateGoodReductionSt := by sorry
