-- Prove2me | Theorems.hex_95.hex_c9.Thm_PI_NRCW_epsM_mul_self
-- name    : PI.NRCW.epsM_mul_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:38.655603+00:00
-- url     : https://prove2.me/theorems/95c9853f-ff6d-5c52-a875-6e3dc89f3da5
-- title:
--   NRCW: eps M mul self
-- statement:
--   The NRCW construction uses the eps M mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L121-L125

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

theorem PI.NRCW.epsM_mul_self (r : ℕ) : (epsM r : Matrix (Fin (r + 1)) (Fin (r + 1)) K) * epsM r = 1 := by sorry
