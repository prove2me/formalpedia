-- Prove2me | Theorems.hex_75.hex_f3.Thm_PI_AprimeInfW_aprimeInf_of_leaves
-- name    : PI.AprimeInfW.aprimeInf_of_leaves
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:53.119745+00:00
-- url     : https://prove2.me/theorems/75f39cbb-d2b9-54b9-b8f7-eae51a755cd8
-- title:
--   Aprime Inf W: aprime Inf of leaves
-- statement:
--   The Aprime Inf W construction uses the aprime Inf of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/AprimeInfOfLeaves.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/AprimeInfOfLeaves.lean#L22-L24

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_7a.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ClauseUnique
import Definitions.hex_8a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AinfValueOf
import Definitions.hex_0b.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GinfTestHolds
import Definitions.hex_cf.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AprimeInfOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW

theorem PI.AprimeInfW.aprimeInf_of_leaves (hE : ExInf) (hP : PushInf) (hW : WeilInf) (hC : MassDataMassesW.HinfCompact) :
    Formalism.L2.SG.Pf.NcReal.AprimeInf := by sorry
