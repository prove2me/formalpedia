-- Prove2me | Theorems.hex_6f.hex_fc.Thm_PI_VolStabSW_locPos_holds
-- name    : PI.VolStabSW.locPos_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:29.638124+00:00
-- url     : https://prove2.me/theorems/6ffcdb31-ecfc-425d-a47e-3346a73678dc
-- title:
--   Vol Stab SW: loc Pos holds
-- statement:
--   The Vol Stab SW construction uses the loc Pos holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocPosV.lean#L15-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocPosV.lean#L15-L88

import Mathlib
import Definitions.hex_c3.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensPos
import Definitions.hex_0c.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHF
import Definitions.hex_d3.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVAll
import Definitions.hex_00.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVNA
import Definitions.hex_30.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocPosV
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set LocPosW
open scoped TensorProduct ENNReal

theorem PI.VolStabSW.locPos_holds : LocPos := by sorry
