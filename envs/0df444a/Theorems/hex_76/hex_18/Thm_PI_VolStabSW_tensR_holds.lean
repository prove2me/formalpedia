-- Prove2me | Theorems.hex_76.hex_18.Thm_PI_VolStabSW_tensR_holds
-- name    : PI.VolStabSW.tensR_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:48.189709+00:00
-- url     : https://prove2.me/theorems/76181b1b-ff42-4d8f-857c-48bc51ac0259
-- title:
--   Vol Stab SW: tens R holds
-- statement:
--   The Vol Stab SW construction uses the tens R holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DensInfAll.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DensInfAll.lean#L12-L38

import Mathlib
import Definitions.hex_b2.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfTR
import Definitions.hex_11.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
open PI.AdicCompletionValuation

theorem PI.VolStabSW.tensR_holds : TensR := by sorry
