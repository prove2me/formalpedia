-- Prove2me | Theorems.hex_d5.hex_df.Thm_PI_AprimeInfW_kerMeas_holds
-- name    : PI.AprimeInfW.kerMeas_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:01.836876+00:00
-- url     : https://prove2.me/theorems/d5df428f-fa97-5bce-9d38-a40943e9a105
-- title:
--   Aprime Inf W: ker Meas holds
-- statement:
--   The Aprime Inf W construction uses the ker Meas holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/KerMeasHolds.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/KerMeasHolds.lean#L67-L93

import Mathlib
import Definitions.hex_f9.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LintegralMulRightOfMem
import Definitions.hex_ff.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HaarUniqInfHolds
import Definitions.hex_c8.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_KerMeasHolds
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
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.kerMeas_holds : KerMeas := by sorry
