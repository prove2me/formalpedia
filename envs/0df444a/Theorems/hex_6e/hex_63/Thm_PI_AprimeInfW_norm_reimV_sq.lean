-- Prove2me | Theorems.hex_6e.hex_63.Thm_PI_AprimeInfW_norm_reimV_sq
-- name    : PI.AprimeInfW.norm_reimV_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:57:18.322085+00:00
-- url     : https://prove2.me/theorems/6e63c0d4-68c2-5fa8-a629-31f43f58b7c6
-- title:
--   Aprime Inf W: norm reim V sq
-- statement:
--   The Aprime Inf W construction uses the norm reim V sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/NuBridge.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/NuBridge.lean#L48-L52

import Mathlib
import Definitions.hex_5f.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridgeA
import Definitions.hex_be.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridge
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
open scoped TensorProduct RealInnerProductSpace FourierTransform ComplexConjugate
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
variable {V : Type} [Fintype V] {n m : ℕ}

theorem PI.AprimeInfW.norm_reimV_sq (M : V → Matrix (Fin n) (Fin m) ℂ) :
    ‖reimV M‖ ^ 2 = ∑ v, ∑ i, ∑ j, ‖M v i j‖ ^ 2 := by sorry
