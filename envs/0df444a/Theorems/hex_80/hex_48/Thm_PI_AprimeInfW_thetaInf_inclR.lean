-- Prove2me | Theorems.hex_80.hex_48.Thm_PI_AprimeInfW_thetaInf_inclR
-- name    : PI.AprimeInfW.thetaInf_inclR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:16:47.915915+00:00
-- url     : https://prove2.me/theorems/80480279-ab17-508d-8aeb-92c36fef5e4d
-- title:
--   Aprime Inf W: theta Inf incl R
-- statement:
--   The Aprime Inf W construction uses the theta Inf incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/StdConjExOfWitt.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/StdConjExOfWitt.lean#L91-L93

import Mathlib
import Definitions.hex_49.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FixIffSpan
import Definitions.hex_b8.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_StdConjExOfWitt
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
  Formalism.L2.SG.Measures
open scoped TensorProduct Matrix

theorem PI.AprimeInfW.thetaInf_inclR {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) (e : X.B.I.E) :
    PI.AprimeInfU.thetaInf X v (inclR (Ainf X.B.I.F) e) = X.B.I.φ v e := by sorry
