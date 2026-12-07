-- Prove2me | Theorems.hex_5d.hex_e5.Thm_Formalism_BasicNotions_CmpTie_LogF_log_sub_mem
-- name    : Formalism.BasicNotions.CmpTie.LogF.log_sub_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:53:58.600281+00:00
-- url     : https://prove2.me/theorems/5de58433-6db5-55a6-a92d-ef60a5d464f1
-- title:
--   Log F: log sub mem
-- statement:
--   The Log F construction uses the log sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/MemKerPowIff.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/MemKerPowIff.lean#L37-L47

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
import Definitions.hex_43.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_MemKerPowIff
import Theorems.hex_fd.hex_84.Thm_Formalism_BasicNotions_CmpTie_Compat_log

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

theorem Formalism.BasicNotions.CmpTie.LogF.log_sub_mem (ε : PreTilt ↥(PadicComplexInt l) l) (h : BdRPlus.theta l (Cmp6.OC l) (u l ε) = 1) (n : ℕ) :
    BdRPlus.log (u l ε) h - sA l ε n ∈ RingHom.ker (BdRPlus.thetaC l (PadicComplexInt l)) ^ n := by sorry
