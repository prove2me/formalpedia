-- Prove2me | Theorems.hex_b7.hex_ee.Thm_P2M_PI_IwaMeasEx_MH_char_eq_of_map__9a133f192127
-- name    : P2M_PI_IwaMeasEx_MH_char_eq_of_map__9a133f192127
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:14:34.475785+00:00
-- url     : https://prove2.me/theorems/b7ee4b05-d0d9-5a6b-b92d-1838e95fb98a
-- title:
--   P2 M PI Iwa Meas Ex MH char eq of map  9a133f192127: P2 M PI Iwa Meas Ex MH char eq of map  9a133f192127
-- statement:
--   The P2 M PI Iwa Meas Ex MH char eq of map  9a133f192127 construction uses the P2 M PI Iwa Meas Ex MH char eq of map  9a133f192127 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/PseudoMetrizableAEf.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/PseudoMetrizableAEf.lean#L17-L32

import Definitions.hex_fa.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_CharEqOneOfPreimage
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MH
open MeasureTheory Measure Topology Set Filter
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

theorem P2M_PI_IwaMeasEx_MH_char_eq_of_map__9a133f192127 (μ : Measure A) [μ.IsAddHaarMeasure] (φ : A ≃ₜ+ A) {c : ℝ≥0} (hc : c ≠ 0)
    (h : μ.map φ = c • μ) : addEquivAddHaarChar φ = c⁻¹ := by sorry

alias «PI».«IwaMeasEx».«MH».«char_eq_of_map'» := P2M_PI_IwaMeasEx_MH_char_eq_of_map__9a133f192127
