-- Prove2me | Theorems.hex_bc.hex_47.Thm_PI_SupportDatumW_exists_mul_of_range_le
-- name    : PI.SupportDatumW.exists_mul_of_range_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:25:42.336002+00:00
-- url     : https://prove2.me/theorems/bc479ae5-a299-40ba-88ef-15bdaebcf88f
-- title:
--   Support Datum W: exists mul of range le
-- statement:
--   The Support Datum W construction uses the exists mul of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ExistsMulOfRangeLe.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/ExistsMulOfRangeLe.lean#L29-L41

import Mathlib
import Definitions.hex_e7.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ExistsMulOfRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SupportDatumW
open Matrix
variable {R : Type} [CommRing R]

theorem PI.SupportDatumW.exists_mul_of_range_le {m : Type} [Fintype m] [DecidableEq m] (P Q : Matrix m m R)
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range Q.mulVecLin) :
    ∃ G : Matrix m m R, P = Q * G := by sorry
