-- Prove2me | Theorems.hex_6a.hex_d5.Thm_PI_AprimeInfW_isOpen_units_Ainf
-- name    : PI.AprimeInfW.isOpen_units_Ainf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:29.892279+00:00
-- url     : https://prove2.me/theorems/6ad59894-5a94-56df-af5e-011102dbf406
-- title:
--   Aprime Inf W: is Open units Ainf
-- statement:
--   The Aprime Inf W construction uses the is Open units Ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushLF.lean#L178-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushLF.lean#L178-L186

import Mathlib
import Definitions.hex_de.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushInv
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushLF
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
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets Matrix

theorem PI.AprimeInfW.isOpen_units_Ainf (F : Type) [Field F] [NumberField F] : IsOpen {x : InfiniteAdeleRing F | IsUnit x} := by sorry
