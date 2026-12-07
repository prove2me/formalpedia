-- Prove2me | Theorems.hex_98.hex_4c.Thm_Formalism_BasicNotions_CmpTie_LogF_isLog_iff
-- name    : Formalism.BasicNotions.CmpTie.LogF.isLog_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:53:59.033287+00:00
-- url     : https://prove2.me/theorems/984c2de9-21c9-516e-88fa-170451460b8c
-- title:
--   Log F: is Log iff
-- statement:
--   The Log F construction uses the is Log iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/MemKerPowIff.lean#L49-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/MemKerPowIff.lean#L49-L69

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
import Definitions.hex_43.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_MemKerPowIff
import Theorems.hex_fd.hex_84.Thm_Formalism_BasicNotions_CmpTie_Compat_log
import Theorems.hex_1f.hex_84.Thm_PositivityTheory_LocInh_isLog_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.LogF
open Reformulated.AutPerF
variable (l : ℕ) [Fact l.Prime]

theorem Formalism.BasicNotions.CmpTie.LogF.isLog_iff (ε : PreTilt ↥(PadicComplexInt l) l) (y : B l) :
    (∃ h : BdRPlus.theta l (Cmp6.OC l) (u l ε) = 1, y = BdRPlus.log (u l ε) h) ↔ Cmp6.IsLogA l ε y := by sorry
