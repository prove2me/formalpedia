-- Prove2me | Theorems.hex_bc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_charGerm_holds
-- name    : Formalism.L2.FormalSeriesBounds.charGerm_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:33:50.106671+00:00
-- url     : https://prove2.me/theorems/bc8fe8f9-823c-5149-9c60-c5b77a37120c
-- title:
--   Formal Series Bounds: char Germ holds
-- statement:
--   The Formal Series Bounds construction uses the char Germ holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ChartHypothesisOfCharacters.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ChartHypothesisOfCharacters.lean#L54-L70

import Definitions.hex_15.hex_1e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffPderivUncurry
import Definitions.hex_21.hex_d3.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSingleSubstOfLowDegree
import Definitions.hex_78.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ChG VP

theorem Formalism.L2.FormalSeriesBounds.charGerm_holds : CharGermSt := by sorry
