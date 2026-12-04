-- Prove2me | Theorems.hex_bb.hex_43.Thm_PI_AprimeInfW_row_eq
-- name    : PI.AprimeInfW.row_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:02:44.492288+00:00
-- url     : https://prove2.me/theorems/bb43ebfb-be96-59c9-af75-121f75fae91f
-- title:
--   Aprime Inf W: row eq
-- statement:
--   The Aprime Inf W construction uses the row eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetNZHolds.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DetNZHolds.lean#L51-L55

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

theorem PI.AprimeInfW.row_eq {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (v : Fin (D.R.rS + 1 + D.R.rS) → X.B.I.E)
    (i : Fin (D.R.rS + 1 + D.R.rS)) :
    X.ιE ((gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u')) *ᵥ v) i) =
      ∑ j, (VS D).hT (wF X u' i) (wF X u' j) * X.ιE (v j) := by sorry
