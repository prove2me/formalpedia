-- Prove2me | Theorems.hex_c8.hex_e6.Thm_PI_NRCW_sgLo_conjTranspose
-- name    : PI.NRCW.sgLo_conjTranspose
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:44:32.53416+00:00
-- url     : https://prove2.me/theorems/c8e6651a-da96-55d7-9d25-42dd3a16d39a
-- title:
--   NRCW: sg Lo conj Transpose
-- statement:
--   The NRCW construction uses the sg Lo conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L111-L117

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
variable [StarRing K]

theorem PI.NRCW.sgLo_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) K) : sgLo Uᴴ = star (sgUp U) := by sorry
