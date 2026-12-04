-- Prove2me | Theorems.hex_cf.hex_0c.Thm_PI_AprimeInfW_rowsZ_holds
-- name    : PI.AprimeInfW.rowsZ_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:45:54.877303+00:00
-- url     : https://prove2.me/theorems/cf0c2fba-ec30-59ef-b4fe-e14634aba9da
-- title:
--   Aprime Inf W: rows Z holds
-- statement:
--   The Aprime Inf W construction uses the rows Z holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/RowsZP.lean#L12-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/RowsZP.lean#L12-L69

import Mathlib
import Definitions.hex_3c.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamDer
import Definitions.hex_c3.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_RowsZP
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
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix

theorem PI.AprimeInfW.rowsZ_holds : RowsZ := by sorry
