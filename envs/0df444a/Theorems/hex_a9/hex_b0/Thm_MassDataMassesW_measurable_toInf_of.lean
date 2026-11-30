-- Prove2me | Theorems.hex_a9.hex_b0.Thm_MassDataMassesW_measurable_toInf_of
-- name    : MassDataMassesW.measurable_toInf_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:54:49.86337+00:00
-- url     : https://prove2.me/theorems/a9b0a060-a959-5f45-a380-f39516c420e5
-- title:
--   Mass Data Masses W: measurable to Inf of
-- statement:
--   The Mass Data Masses W construction uses the measurable to Inf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/EllipticCentralizerQuotientCompact.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/EllipticCentralizerQuotientCompact.lean#L99-L101

import Mathlib
import Definitions.hex_76.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NVolAllOf
import Definitions.hex_45.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_EllipticCentralizerQuotientCompact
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
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem MassDataMassesW.measurable_toInf_of (hS : SplitIso) : Measurable (X.toInf hb) := by sorry
