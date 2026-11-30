-- Prove2me | Theorems.hex_62.hex_32.Thm_Formalism_L2_FormalSeriesBounds_projLieSelf_of
-- name    : Formalism.L2.FormalSeriesBounds.projLieSelf_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:19:21.380949+00:00
-- url     : https://prove2.me/theorems/623265fb-ab21-5732-b6c8-4ffe7d992394
-- title:
--   Formal Series Bounds: proj Lie Self of
-- statement:
--   The Formal Series Bounds construction uses the proj Lie Self of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjLieSelf.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjLieSelf.lean#L39-L61

import Definitions.hex_76.hex_eb.Def_Formalism_LocalToGlobal_CharacterGerms_ProjFBOfEig
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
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
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie RowTiePSplit RowTiePKey

theorem Formalism.L2.FormalSeriesBounds.projLieSelf_of (hE : KeyEigSt) : ProjLieSelfSt := by sorry
