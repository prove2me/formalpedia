-- Prove2me | Theorems.hex_86.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_funEqCore_holds
-- name    : Formalism.L2.FormalSeriesBounds.funEqCore_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:25.925396+00:00
-- url     : https://prove2.me/theorems/86a8a22b-14a8-54f2-8c1d-4c8cae42f7a9
-- title:
--   Formal Series Bounds: fun Eq Core holds
-- statement:
--   The Formal Series Bounds construction uses the fun Eq Core holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FunEqCoreHolds.lean#L107-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FunEqCoreHolds.lean#L107-L134

import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_aa.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_FunEqCoreHolds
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
open FunEq MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ

theorem Formalism.L2.FormalSeriesBounds.funEqCore_holds : FunEqCoreSt := by sorry
