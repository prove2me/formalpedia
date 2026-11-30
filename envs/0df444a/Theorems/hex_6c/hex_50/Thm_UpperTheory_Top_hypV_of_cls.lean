-- Prove2me | Theorems.hex_6c.hex_50.Thm_UpperTheory_Top_hypV_of_cls
-- name    : UpperTheory.Top.hypV_of_cls
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:17:17.040323+00:00
-- url     : https://prove2.me/theorems/6c50ea30-2267-5b45-b0ef-b961f92b4609
-- title:
--   Top: hyp V of cls
-- statement:
--   The Top construction uses the hyp V of cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ZeroFreeAllOfTopG.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ZeroFreeAllOfTopG.lean#L16-L17

import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
import Definitions.hex_c7.hex_27.Def_Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_23.hex_04.Def_Development_AutomorphicArithmetic_CharacterBoxes_ZeroFreeAllOfTopG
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX

theorem UpperTheory.Top.hypV_of_cls (ψ : PChar) (la : ℝ) {eps : ℝ} (Fm : FamP eps) (h : (GChi ψ).cls la Fm) : HypV Fm.toFamCore := by sorry
