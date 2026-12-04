-- Prove2me | Theorems.hex_b1.hex_b7.Thm_PI_AprimeInfW_tupH_eq
-- name    : PI.AprimeInfW.tupH_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:38.116076+00:00
-- url     : https://prove2.me/theorems/b1b76fd8-32ac-5ee6-b9f0-d03d77a5d51b
-- title:
--   Aprime Inf W: tup H eq
-- statement:
--   The Aprime Inf W construction uses the tup H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetNZHolds.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetNZHolds.lean#L15-L23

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

theorem PI.AprimeInfW.tupH_eq {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) :
    tupH (frameOf X u') = fun i => X.crd (wF X u' i) := by sorry
