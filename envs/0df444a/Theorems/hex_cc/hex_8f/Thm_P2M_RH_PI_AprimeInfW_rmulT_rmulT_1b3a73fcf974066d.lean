-- Prove2me | Theorems.hex_cc.hex_8f.Thm_P2M_RH_PI_AprimeInfW_rmulT_rmulT_1b3a73fcf974066d
-- name    : P2M_RH_PI_AprimeInfW_rmulT_rmulT_1b3a73fcf974066d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:07.690484+00:00
-- url     : https://prove2.me/theorems/cc8f04cf-2d7c-5d3b-89bd-2eb57ca188c9
-- title:
--   P2 M RH PI Aprime Inf W rmul T rmul T 1b3a73fcf974066d: P2 M RH PI Aprime Inf W rmul T rmul T 1b3a73fcf974066d
-- statement:
--   The P2 M RH PI Aprime Inf W rmul T rmul T 1b3a73fcf974066d construction uses the P2 M RH PI Aprime Inf W rmul T rmul T 1b3a73fcf974066d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/JacCut.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/JacCut.lean#L13-L18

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

theorem P2M_RH_PI_AprimeInfW_rmulT_rmulT_1b3a73fcf974066d {D : D7} (X : HidaSetting D) (a b : MfI X) (Y : TupI X) :
    rmulT X b (rmulT X a Y) = rmulT X (a * b) Y := by sorry

alias «PI».«AprimeInfW».«rmulT_rmulT» := P2M_RH_PI_AprimeInfW_rmulT_rmulT_1b3a73fcf974066d
