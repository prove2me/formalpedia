-- Prove2me | Theorems.hex_c4.hex_f5.Thm_PI_VolStabS_omUniq_of
-- name    : PI.VolStabS.omUniq_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:13:37.064946+00:00
-- url     : https://prove2.me/theorems/c4f5c21b-edf5-507f-84fa-22cd5703747c
-- title:
--   Vol Stab S: om Uniq of
-- statement:
--   The Vol Stab S construction uses the om Uniq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuInvSt.lean#L50-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/NuInvSt.lean#L50-L75

import Mathlib
import Definitions.hex_d3.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoNuFin
import Definitions.hex_63.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvSt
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

theorem PI.VolStabS.omUniq_of (hD : DetAdm) : OmUniq := by sorry
