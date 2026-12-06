-- Prove2me | Theorems.hex_6c.hex_3c.Thm_Cmp6_comparison_algebraMap_ainf
-- name    : Cmp6.comparison_algebraMap_ainf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:30.747391+00:00
-- url     : https://prove2.me/theorems/6c3c5856-2088-5c8b-92a4-6f4a4704dcd2
-- title:
--   Cmp6: comparison algebra Map ainf
-- statement:
--   The Cmp6 construction uses the comparison algebra Map ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PadicPeriodAlgebraMaps/CPAlgebraMapPadic.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/PadicPeriodAlgebraMaps/CPAlgebraMapPadic.lean#L23-L26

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

theorem Cmp6.comparison_algebraMap_ainf (a : Reformulated.AutPerF.Ainf l (OC l)) :
    cP l (algebraMap _ (Reformulated.AutPerF.BdRPlus l (OC l)) a) = Formalism.Per6.aD l a := by sorry
