-- Prove2me | Theorems.hex_b0.hex_2b.Thm_PI_AprimeInfW_hT_ze
-- name    : PI.AprimeInfW.hT_ze
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:21.938913+00:00
-- url     : https://prove2.me/theorems/b02b1dd3-144c-5bad-8bc0-820f35e88ba7
-- title:
--   Aprime Inf W: h T ze
-- statement:
--   The Aprime Inf W construction uses the h T ze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetNZHolds.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetNZHolds.lean#L39-L43

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushSupp
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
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
open scoped TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.S Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.AprimeInfW.hT_ze {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (a : Fin D.R.rS) :
    (VS D).hT (X.zu u') (X.eX a) = 0 := by sorry
