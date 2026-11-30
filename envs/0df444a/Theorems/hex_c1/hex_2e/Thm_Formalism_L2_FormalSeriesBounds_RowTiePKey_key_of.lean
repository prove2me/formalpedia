-- Prove2me | Theorems.hex_c1.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_key_of
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKey.key_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:32:48.156047+00:00
-- url     : https://prove2.me/theorems/c12e3115-5795-5a26-b081-19239cc212eb
-- title:
--   Row Tie PKey: key of
-- statement:
--   The Row Tie PKey construction uses the key of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyGlue.lean#L112-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyGlue.lean#L112-L126

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_9f.hex_61.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie

theorem Formalism.L2.FormalSeriesBounds.RowTiePKey.key_of (hE : KeyEigSt) (hR : KeyResSt) (hD : KeyDeltaSt) : KeySt := by sorry
