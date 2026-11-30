-- Prove2me | Theorems.hex_79.hex_e2.Thm_PI_ScalarPairDr_W_G_eq
-- name    : PI.ScalarPairDr.W.G_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:47:08.131461+00:00
-- url     : https://prove2.me/theorems/79e27acc-c087-4d05-b99c-b7baa2e2291c
-- title:
--   W: G eq
-- statement:
--   The W construction uses the G eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/XLeOrthXplus.lean#L140-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/XLeOrthXplus.lean#L140-L144

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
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
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.ScalarPairDr.W.G_eq (F : FlagG S r T) (F' : FlagG S r T') :
    Gflag F F' = (Zhat F F').det * star (Zhat F F').det -
      T * T' * (((Zhat F F').submatrix Fin.castSucc Fin.castSucc).det *
        star ((Zhat F F').submatrix Fin.castSucc Fin.castSucc).det) := by sorry
