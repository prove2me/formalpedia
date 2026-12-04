-- Prove2me | Theorems.hex_d5.hex_05.Thm_PI_AprimeInfW_properOrb_of_one
-- name    : PI.AprimeInfW.properOrb_of_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:30:45.546276+00:00
-- url     : https://prove2.me/theorems/d5050ee8-79de-5a7e-a66c-973e8eab608c
-- title:
--   Aprime Inf W: proper Orb of one
-- statement:
--   The Aprime Inf W construction uses the proper Orb of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ProperOne.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ProperOne.lean#L47-L58

import Mathlib
import Definitions.hex_48.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperCut
import Definitions.hex_2e.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperOne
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
open MeasureTheory Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.properOrb_of_one (h1 : ProperOne) (hI : InvNbhd) : ProperOrb := by sorry
