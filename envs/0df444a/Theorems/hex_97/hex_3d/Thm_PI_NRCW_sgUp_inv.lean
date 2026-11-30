-- Prove2me | Theorems.hex_97.hex_3d.Thm_PI_NRCW_sgUp_inv
-- name    : PI.NRCW.sgUp_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:36.115113+00:00
-- url     : https://prove2.me/theorems/973d3e04-28d8-551f-ae64-b907914fc1c9
-- title:
--   NRCW: sg Up inv
-- statement:
--   The NRCW construction uses the sg Up inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L96-L100

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open Formalism.MainNotions.S PI.PairValDefs Matrix
variable {K : Type} [Field K] [NumberField K]

theorem PI.NRCW.sgUp_inv {N : ℕ} {U : Matrix (Fin N) (Fin N) K} (hU : IsUpUni U) : sgUp U⁻¹ = - sgUp U := by sorry
