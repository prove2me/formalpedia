-- Prove2me | Theorems.hex_a3.hex_bf.Thm_PI_AprimeInfW_thetaInf_tmul
-- name    : PI.AprimeInfW.thetaInf_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:16:07.399128+00:00
-- url     : https://prove2.me/theorems/a3bf3b88-c6df-5ff3-a1a1-463f212a14c7
-- title:
--   Aprime Inf W: theta Inf tmul
-- statement:
--   The Aprime Inf W construction uses the theta Inf tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/StdConjExOfWitt.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/StdConjExOfWitt.lean#L47-L50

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

theorem PI.AprimeInfW.thetaInf_tmul {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) (c : Ainf X.B.I.F) (e : X.B.I.E) :
    PI.AprimeInfU.thetaInf X v (c ⊗ₜ[X.B.I.F] e) = PI.AprimeInfU.evInf X v c * X.B.I.φ v e := by sorry
