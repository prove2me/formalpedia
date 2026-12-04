-- Prove2me | Theorems.hex_9b.hex_0d.Thm_GlobalTheory_Core_AtG_builtG_intro
-- name    : GlobalTheory.Core.AtG.builtG_intro
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:22:42.606492+00:00
-- url     : https://prove2.me/theorems/9b0de8e0-39f2-5704-b37c-13bbf60ee0b6
-- title:
--   At G: built G intro
-- statement:
--   The At G construction uses the built G intro property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/BuiltGIntro.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/BuiltGIntro.lean#L17-L19

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SumConsecutiveRanks
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG
open Formalism.BasicNotions NumberField GlobalTheory.Mem GlobalTheory.Mem.Col2

theorem GlobalTheory.Core.AtG.builtG_intro {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (h : I.Ok)
    (hJ : I.JetsIn) (l0 : I.Law0 l) (EX : ErrX (I.rec7 l Z)) (e : EX.piG = X.piG) : BuiltG (I.rec7 l Z) EX := by sorry
