-- Prove2me | Theorems.hex_89.hex_cf.Thm_Formalism_BasicNotions_CmpTie_LogF_mem_ker_pow_iff
-- name    : Formalism.BasicNotions.CmpTie.LogF.mem_ker_pow_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:53:58.124171+00:00
-- url     : https://prove2.me/theorems/89cf3325-6835-5ba6-a28f-0371fd2e1d18
-- title:
--   Log F: mem ker pow iff
-- statement:
--   The Log F construction uses the mem ker pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/MemKerPowIff.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/MemKerPowIff.lean#L14-L17

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
import Definitions.hex_43.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_MemKerPowIff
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

theorem Formalism.BasicNotions.CmpTie.LogF.mem_ker_pow_iff (x : B l) (n : ℕ) :
    x ∈ RingHom.ker (BdRPlus.thetaC l (PadicComplexInt l)) ^ n ↔ BdRPlus.eval l (Cmp6.OC l) n x = 0 := by sorry
