-- Prove2me | Theorems.hex_8b.hex_07.Thm_MassDataMassesW_prod_rect_of_ne_zero
-- name    : MassDataMassesW.prod_rect_of_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:02.10223+00:00
-- url     : https://prove2.me/theorems/8b077a33-88e7-502f-9a5e-7355a20e71d9
-- title:
--   Mass Data Masses W: prod rect of ne zero
-- statement:
--   The Mass Data Masses W construction uses the prod rect of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/EllipticCentralizerQuotientCompact.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/EllipticCentralizerQuotientCompact.lean#L13-L28

import Mathlib
import Definitions.hex_76.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NVolAllOf
import Definitions.hex_45.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_EllipticCentralizerQuotientCompact
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW

theorem MassDataMassesW.prod_rect_of_ne_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) (h0 : μ.prod ν ≠ 0) {s : Set α} {t : Set β} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : μ.prod ν (s ×ˢ t) = μ s * ν t := by sorry
