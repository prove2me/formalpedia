-- Prove2me | Theorems.hex_b3.hex_27.Thm_GlobalTheory_SignedHC_GridData_nMinus_lam_of_even
-- name    : GlobalTheory.SignedHC.GridData.nMinus_lam_of_even
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:13.500786+00:00
-- url     : https://prove2.me/theorems/b327c683-db65-5b14-b0c3-60468fb66a8c
-- title:
--   Grid Data: n Minus lam of even
-- statement:
--   The Grid Data construction uses the n Minus lam of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardMinusSignsHalfOfEven.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardMinusSignsHalfOfEven.lean#L18-L43

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMinusSignsHalfOfEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC
open Finset
open GlobalTheory.SignedHC.GridData

theorem GlobalTheory.SignedHC.GridData.nMinus_lam_of_even (G : GridData) (hm : Even G.m) (hg : 0 < G.ga) : nMinus G.lam = G.m / 2 := by sorry
