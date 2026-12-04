-- Prove2me | Theorems.hex_b8.hex_90.Thm_PI_AprimeInfW_aVal_eq
-- name    : PI.AprimeInfW.aVal_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:39.068463+00:00
-- url     : https://prove2.me/theorems/b890f800-36bd-5ef7-8cee-52251ff980ab
-- title:
--   Aprime Inf W: a Val eq
-- statement:
--   The Aprime Inf W construction uses the a Val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/AinfValueOf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/AinfValueOf.lean#L16-L17

import Mathlib
import Definitions.hex_7a.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ClauseUnique
import Definitions.hex_8a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AinfValueOf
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

theorem PI.AprimeInfW.aVal_eq {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) :
    aVal X u' = KVal X u' / (X.muH u' Set.univ).toReal := by sorry
