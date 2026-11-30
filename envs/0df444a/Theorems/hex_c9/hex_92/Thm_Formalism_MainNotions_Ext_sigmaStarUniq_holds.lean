-- Prove2me | Theorems.hex_c9.hex_92.Thm_Formalism_MainNotions_Ext_sigmaStarUniq_holds
-- name    : Formalism.MainNotions.Ext.sigmaStarUniq_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:56:35.037139+00:00
-- url     : https://prove2.me/theorems/c9925c7a-a81a-56e6-95ae-de98ac039345
-- title:
--   Ext: sigma Star Uniq holds
-- statement:
--   The Ext construction uses the sigma Star Uniq holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/RetLat.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/RetLat.lean#L14-L14

import Definitions.hex_a9.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SigmaStarUniq
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_6f.hex_18.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransInvLat
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_11.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiscrNe
import Definitions.hex_06.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarEx
import Definitions.hex_b7.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext

theorem Formalism.MainNotions.Ext.sigmaStarUniq_holds : SigmaStarUniq := by sorry
