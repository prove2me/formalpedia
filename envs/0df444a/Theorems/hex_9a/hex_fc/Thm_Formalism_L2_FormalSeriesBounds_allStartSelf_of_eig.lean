-- Prove2me | Theorems.hex_9a.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_allStartSelf_of_eig
-- name    : Formalism.L2.FormalSeriesBounds.allStartSelf_of_eig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:38.300264+00:00
-- url     : https://prove2.me/theorems/9afcfd4b-17b6-53c8-a345-afe7121c98de
-- title:
--   Formal Series Bounds: all Start Self of eig
-- statement:
--   The Formal Series Bounds construction uses the all Start Self of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjLieSelf.lean#L63-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePProjLieSelf.lean#L63-L63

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

theorem Formalism.L2.FormalSeriesBounds.allStartSelf_of_eig (hE : RowTiePKey.KeyEigSt) : AllStartSelfSt := by sorry
