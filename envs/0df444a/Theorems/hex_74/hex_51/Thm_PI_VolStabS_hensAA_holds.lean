-- Prove2me | Theorems.hex_74.hex_51.Thm_PI_VolStabS_hensAA_holds
-- name    : PI.VolStabS.hensAA_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:36:24.513039+00:00
-- url     : https://prove2.me/theorems/7451742c-cd44-5afe-897d-2b82a053dab2
-- title:
--   Vol Stab S: hens AA holds
-- statement:
--   The Vol Stab S construction uses the hens AA holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHH.lean#L178-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHH.lean#L178-L377

import Mathlib
import Definitions.hex_1f.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHL
import Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
import Definitions.hex_17.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix

theorem PI.VolStabS.hensAA_holds : HensAA := by sorry
