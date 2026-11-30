-- Prove2me | Theorems.hex_99.hex_0e.Thm_PI_VolStabS_densInf_of_tens
-- name    : PI.VolStabS.densInf_of_tens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:02:55.912435+00:00
-- url     : https://prove2.me/theorems/990e29e4-8274-5a59-aa88-dcc9713e5c1c
-- title:
--   Vol Stab S: dens Inf of tens
-- statement:
--   The Vol Stab S construction uses the dens Inf of tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfCo.lean#L177-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfCo.lean#L177-L178

import Mathlib
import Definitions.hex_7e.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTop
import Definitions.hex_19.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCo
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Topology
open scoped TensorProduct
open PI.AdicCompletionValuation

theorem PI.VolStabS.densInf_of_tens (h2 : TensR) (h3 : FreeSurj) : DensInf := by sorry
