-- Prove2me | Theorems.hex_99.hex_a9.Thm_PI_VolStabS_omInv_of
-- name    : PI.VolStabS.omInv_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:02:46.727474+00:00
-- url     : https://prove2.me/theorems/99a9b54d-d3d1-5915-810e-2c2eb02dec11
-- title:
--   Vol Stab S: om Inv of
-- statement:
--   The Vol Stab S construction uses the om Inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuInvLoc.lean#L42-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuInvLoc.lean#L42-L86

import Mathlib
import Definitions.hex_63.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvSt
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_4a.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvLoc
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct ENNReal

theorem PI.VolStabS.omInv_of (hG : GramPres) (hP : PullLoc) : OmInv := by sorry
