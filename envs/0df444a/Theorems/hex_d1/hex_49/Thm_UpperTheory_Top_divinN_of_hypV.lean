-- Prove2me | Theorems.hex_d1.hex_49.Thm_UpperTheory_Top_divinN_of_hypV
-- name    : UpperTheory.Top.divinN_of_hypV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:17:04.994132+00:00
-- url     : https://prove2.me/theorems/d149a2a0-e53c-5cbb-b533-b06a1fb78e8b
-- title:
--   Top: divin N of hyp V
-- statement:
--   The Top construction uses the divin N of hyp V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/DivinNOfHypV.lean#L117-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/DivinNOfHypV.lean#L117-L130

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_80.hex_ef.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExistsPageN
import Definitions.hex_c7.hex_27.Def_Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions

theorem UpperTheory.Top.divinN_of_hypV {eps : ℝ} (Fm : FamP eps) (heps : 0 < eps) (hV : HypV Fm.toFamCore) (hN : LinkN Fm) (hR : SmallLevelRankEq Fm) :
    DIVinN Fm := by sorry
