-- Prove2me | Theorems.hex_c1.hex_bf.Thm_PI_NRCW_zhatOM_eq
-- name    : PI.NRCW.zhatOM_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:26:31.084582+00:00
-- url     : https://prove2.me/theorems/c1bfd4b1-9dd9-4971-a835-0db3df21237e
-- title:
--   NRCW: zhat OM eq
-- statement:
--   The NRCW construction uses the zhat OM eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/IsLoUniConjTranspose.lean#L127-L130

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

theorem PI.NRCW.zhatOM_eq {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) K) : ZhatOM Z = Z * epsM r := by sorry
