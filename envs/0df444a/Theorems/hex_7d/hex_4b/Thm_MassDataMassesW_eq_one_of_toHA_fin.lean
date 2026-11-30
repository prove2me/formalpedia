-- Prove2me | Theorems.hex_7d.hex_4b.Thm_MassDataMassesW_eq_one_of_toHA_fin
-- name    : MassDataMassesW.eq_one_of_toHA_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:16:02.543364+00:00
-- url     : https://prove2.me/theorems/7d4b47e6-1fc5-5fd0-b8c7-96f7311a384a
-- title:
--   Mass Data Masses W: eq one of to HA fin
-- statement:
--   The Mass Data Masses W construction uses the eq one of to HA fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/EllipticCentralizerQuotientCompact.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/EllipticCentralizerQuotientCompact.lean#L61-L79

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

theorem MassDataMassesW.eq_one_of_toHA_fin {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (p : X.B.I.GA)
    (h : (splitA X.B.I.cm.sig X.B.I.J (toHA X.B.I hb p)).2 = 1) : p.2 = 1 := by sorry
