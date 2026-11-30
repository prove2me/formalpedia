-- Prove2me | Theorems.hex_95.hex_f4.Thm_PI_OddDualWeyl_Misc_invT_eq
-- name    : PI.OddDualWeyl.Misc.invT_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:14:57.148628+00:00
-- url     : https://prove2.me/theorems/95f4bc95-2b28-4c74-bfc1-3ab9a5593623
-- title:
--   Misc: inv T eq
-- statement:
--   The Misc construction uses the inv T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OddDualWeylJacobian/ExistsEqMulOfColumnSpanLe.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OddDualWeylJacobian/ExistsEqMulOfColumnSpanLe.lean#L54-L61

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_ad.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_ExistsEqMulOfColumnSpanLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl
open PI.OddDualWeyl.Misc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem PI.OddDualWeyl.Misc.invT_eq {n : ℕ} {g g' : Matrix (Fin n) (Fin n) K} (hg : IsUnit g.det) (hg' : IsUnit g'.det)
    (u : Matrix (Fin n) (Fin n) O) (hu : g' = g * u.map (algebraMap O K)) :
    (g⁻¹)ᵀ = (g'⁻¹)ᵀ * (uᵀ).map (algebraMap O K) := by sorry
