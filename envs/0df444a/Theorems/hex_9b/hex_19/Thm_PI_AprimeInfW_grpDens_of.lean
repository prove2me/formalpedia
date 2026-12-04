-- Prove2me | Theorems.hex_9b.hex_19.Thm_PI_AprimeInfW_grpDens_of
-- name    : PI.AprimeInfW.grpDens_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:04.891834+00:00
-- url     : https://prove2.me/theorems/9b19a0e7-27dc-5918-a727-ee2a126dfa18
-- title:
--   Aprime Inf W: grp Dens of
-- statement:
--   The Aprime Inf W construction uses the grp Dens of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpDens.lean#L27-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpDens.lean#L27-L80

import Mathlib
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Definitions.hex_8e.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacOneOfCharts
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_65.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix

theorem PI.AprimeInfW.grpDens_of (hG : GinfDens) (hU : UnimodInf) : GrpDens := by sorry
