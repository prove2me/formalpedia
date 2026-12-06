-- Prove2me | Theorems.hex_b8.hex_fc.Thm_P2M_Cmp6__D_cP_3c3d8a718d23
-- name    : P2M_Cmp6__D_cP_3c3d8a718d23
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:39.845187+00:00
-- url     : https://prove2.me/theorems/b8fc3237-a090-52c3-b172-1be05b98802a
-- title:
--   P2 M Cmp6  D c P 3c3d8a718d23: P2 M Cmp6  D c P 3c3d8a718d23
-- statement:
--   The P2 M Cmp6  D c P 3c3d8a718d23 construction uses the P2 M Cmp6  D c P 3c3d8a718d23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PadicPeriodAlgebraMaps/CPAlgebraMapPadic.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PadicPeriodAlgebraMaps/CPAlgebraMapPadic.lean#L43-L48

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_e1.hex_18.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PadicPeriodAlgebraMaps_CPAlgebraMapPadic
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

theorem P2M_Cmp6__D_cP_3c3d8a718d23 (y : Reformulated.AutPerF.BdRPlus l (OC l)) :
    Formalism.Per6.θD l (cP l y) = Reformulated.AutPerF.BdRPlus.thetaC l (PadicComplexInt l) y := by sorry

alias «Cmp6».«θD_cP» := P2M_Cmp6__D_cP_3c3d8a718d23
