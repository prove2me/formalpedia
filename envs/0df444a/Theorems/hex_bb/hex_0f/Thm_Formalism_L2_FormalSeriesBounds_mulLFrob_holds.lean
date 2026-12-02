-- Prove2me | Theorems.hex_bb.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_mulLFrob_holds
-- name    : Formalism.L2.FormalSeriesBounds.mulLFrob_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:48:53.848358+00:00
-- url     : https://prove2.me/theorems/bb0fba8d-6de8-4208-8c82-9529e5356d5d
-- title:
--   Formal Series Bounds: mul LFrob holds
-- statement:
--   The Formal Series Bounds construction uses the mul LFrob holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L259-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L259-L300

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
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
open MulLFrob MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ

theorem Formalism.L2.FormalSeriesBounds.mulLFrob_holds : MulLFrobSt := by sorry
