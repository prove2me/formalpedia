-- Prove2me | Theorems.hex_4c.hex_42.Thm_Formalism_MainNotions_Ext_CutA_phNormOfUnits_holds
-- name    : Formalism.MainNotions.Ext.CutA.phNormOfUnits_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:25:52.430698+00:00
-- url     : https://prove2.me/theorems/4c420b92-0458-5a81-8526-63a6c2ce1b9a
-- title:
--   Cut A: ph Norm Of Units holds
-- statement:
--   The Cut A construction uses the ph Norm Of Units holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/RetcutA.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/RetcutA.lean#L17-L19

import Definitions.hex_62.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SimeqLimit
import Definitions.hex_2b.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhNormOfUnits
import Definitions.hex_c9.hex_75.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CubeOfTwoIdentities
import Definitions.hex_b7.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SimeqPdInt
import Definitions.hex_8b.hex_5f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BiaddZpLin
import Definitions.hex_27.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhNormUnits
import Definitions.hex_87.hex_5c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PhNormLimit
import Definitions.hex_32.hex_61.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BeDiagZp
import Definitions.hex_49.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetcutA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA

theorem Formalism.MainNotions.Ext.CutA.phNormOfUnits_holds : PhNormOfUnits := by sorry
