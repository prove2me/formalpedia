-- Prove2me | Theorems.hex_6f.hex_53.Thm_Formalism_MainNotions_Ext_CutA_biaddZp_holds
-- name    : Formalism.MainNotions.Ext.CutA.biaddZp_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:55.713445+00:00
-- url     : https://prove2.me/theorems/6f53e3aa-f313-5bab-9e82-22965dc01f33
-- title:
--   Cut A: biadd Zp holds
-- statement:
--   The Cut A construction uses the biadd Zp holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/RetcutA.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/RetcutA.lean#L14-L15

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

theorem Formalism.MainNotions.Ext.CutA.biaddZp_holds : BiaddZp := by sorry
