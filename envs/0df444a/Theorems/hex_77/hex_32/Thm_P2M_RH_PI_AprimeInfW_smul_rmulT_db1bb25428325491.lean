-- Prove2me | Theorems.hex_77.hex_32.Thm_P2M_RH_PI_AprimeInfW_smul_rmulT_db1bb25428325491
-- name    : P2M_RH_PI_AprimeInfW_smul_rmulT_db1bb25428325491
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:41.88754+00:00
-- url     : https://prove2.me/theorems/773257ff-c512-595a-b101-2abb423102cd
-- title:
--   P2 M RH PI Aprime Inf W smul rmul T db1bb25428325491: P2 M RH PI Aprime Inf W smul rmul T db1bb25428325491
-- statement:
--   The P2 M RH PI Aprime Inf W smul rmul T db1bb25428325491 construction uses the P2 M RH PI Aprime Inf W smul rmul T db1bb25428325491 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/JacCut.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/JacCut.lean#L20-L27

import Mathlib
import Definitions.hex_d4.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarCut
import Definitions.hex_a2.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushSupp
import Definitions.hex_81.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacCut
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
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem P2M_RH_PI_AprimeInfW_smul_rmulT_db1bb25428325491 {D : D7} (X : HidaSetting D) (g : HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) (a : MfI X)
    (Y : TupI X) : g • rmulT X a Y = rmulT X a (g • Y) := by sorry

alias «PI».«AprimeInfW».«smul_rmulT» := P2M_RH_PI_AprimeInfW_smul_rmulT_db1bb25428325491
