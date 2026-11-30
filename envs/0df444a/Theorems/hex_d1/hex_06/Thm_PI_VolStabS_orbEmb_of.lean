-- Prove2me | Theorems.hex_d1.hex_06.Thm_PI_VolStabS_orbEmb_of
-- name    : PI.VolStabS.orbEmb_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:35:47.541931+00:00
-- url     : https://prove2.me/theorems/d1062f83-fcd4-5f0d-9d3b-02a15f065821
-- title:
--   Vol Stab S: orb Emb of
-- statement:
--   The Vol Stab S construction uses the orb Emb of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExStabTop.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/ExStabTop.lean#L77-L91

import Definitions.hex_0a.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabSt
import Definitions.hex_0f.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabTop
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

theorem PI.VolStabS.orbEmb_of (hW : SecCtblW) (hP : LCSCPolish) : OrbEmb := by sorry
