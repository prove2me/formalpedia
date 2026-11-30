-- Prove2me | Theorems.hex_bd.hex_70.Thm_PI_VolSemiDirect_W_volume_unipotent_of_steps
-- name    : PI.VolSemiDirect.W.volume_unipotent_of_steps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:24:01.61785+00:00
-- url     : https://prove2.me/theorems/bd700d2e-840c-4dcc-b564-3d6ab3e18ad3
-- title:
--   W: volume unipotent of steps
-- statement:
--   The W construction uses the volume unipotent of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/VolumeUnipotentOfSteps.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/VolumeUnipotentOfSteps.lean#L11-L33

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_a7.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory

theorem PI.VolSemiDirect.W.volume_unipotent_of_steps (hSub : SubLCSC) (hFD : FDExG) (hPr : ProdHaarG) (hV : VolG)
    (hLC : LcscHA) (hD : DiscHA) (hCl : ClosedStep) (hSe : SemiStep) (hCo : ConjStep) :
    PI.VolSemiDirect.VolumeUnipotentAllCM := by sorry
