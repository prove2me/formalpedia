-- Prove2me | Theorems.hex_53.hex_74.Thm_PI_AprimeInfW_isOpen_units_tens
-- name    : PI.AprimeInfW.isOpen_units_tens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:09:34.083517+00:00
-- url     : https://prove2.me/theorems/5374cb79-ab08-50da-9460-7f74ec04526e
-- title:
--   Aprime Inf W: is Open units tens
-- statement:
--   The Aprime Inf W construction uses the is Open units tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstTestOfPolarWh.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstTestOfPolarWh.lean#L12-L34

import Mathlib
import Definitions.hex_09.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperW
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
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
open MeasureTheory Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.isOpen_units_tens {D : D7} (X : HidaSetting D) :
    IsOpen {x : Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E | IsUnit x} := by sorry
