-- Prove2me | Theorems.hex_ac.hex_fd.Thm_Cmp6_cD_fil
-- name    : Cmp6.cD_fil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:29.656872+00:00
-- url     : https://prove2.me/theorems/acfd9aae-18c1-5c38-a777-4c42d8b45ab7
-- title:
--   Cmp6: c D fil
-- statement:
--   The Cmp6 construction uses the c D fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/ThetaKernelDeRham/KerThetaEqSpanSymmTBdR.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/ThetaKernelDeRham/KerThetaEqSpanSymmTBdR.lean#L44-L49

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_1d.hex_26.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_ThetaKernelDeRham_KerThetaEqSpanSymmTBdR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.cD_fil (a : ℤ) (x : Reformulated.AutPerF.BdR l (OC l)) :
    x ∈ Reformulated.AutPerF.BdR.fil l (OC l) a ↔ cD l x ∈ Formalism.Per6.FilD l a := by sorry
