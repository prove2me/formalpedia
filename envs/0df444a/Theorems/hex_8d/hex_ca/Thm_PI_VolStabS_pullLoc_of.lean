-- Prove2me | Theorems.hex_8d.hex_ca.Thm_PI_VolStabS_pullLoc_of
-- name    : PI.VolStabS.pullLoc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:02:26.765132+00:00
-- url     : https://prove2.me/theorems/8dca2752-4ab3-585d-b14c-b250986ba08f
-- title:
--   Vol Stab S: pull Loc of
-- statement:
--   The Vol Stab S construction uses the pull Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/PullLocSt.lean#L59-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/PullLocSt.lean#L59-L88

import Mathlib
import Definitions.hex_4a.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvLoc
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_93.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PullLocSt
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
  Matrix
open scoped TensorProduct

theorem PI.VolStabS.pullLoc_of (hC : CompG) (hI : FibInvInf) (hV : FibInvV) : PullLoc := by sorry
