-- Prove2me | Theorems.hex_aa.hex_eb.Thm_Formalism_IndefR_CxPass_cutPassage3_of_S
-- name    : Formalism.IndefR.CxPass.cutPassage3_of_S
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:50:37.380136+00:00
-- url     : https://prove2.me/theorems/aaeb766f-8426-5e68-b7b8-ad9c4c2cac4d
-- title:
--   Cx Pass: cut Passage3 of S
-- statement:
--   The Cx Pass construction uses the cut Passage3 of S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CutPassage3SOfSteps.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CutPassage3SOfSteps.lean#L126-L130

import Mathlib
import Definitions.hex_9f.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_InBlock
import Definitions.hex_94.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassA
import Definitions.hex_89.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3SOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage

theorem Formalism.IndefR.CxPass.cutPassage3_of_S (h : CutPassage3S) : CutPassage3 := by sorry
