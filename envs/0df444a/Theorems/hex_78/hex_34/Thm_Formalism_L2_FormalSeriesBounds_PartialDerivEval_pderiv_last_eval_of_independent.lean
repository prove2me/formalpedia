-- Prove2me | Theorems.hex_78.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_last_eval_of_independent
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_last_eval_of_independent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:39:53.034386+00:00
-- url     : https://prove2.me/theorems/7834ec7d-c58f-4b9d-a81d-13f0bee268c7
-- title:
--   Partial Deriv Eval: pderiv last eval of independent
-- statement:
--   The Partial Deriv Eval construction uses the pderiv last eval of independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L224-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L224-L237

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_last_eval_of_independent (A : Pt C 3 dd) (hA0 : ∀ j, constantCoeff (A j) = 0) (i : Fin dd)
    (hA : ∀ j, pderiv C ((2 : Fin 3), i) (A j) = 0) (f : PS C 2 dd) :
    pderiv C ((2 : Fin 3), i) (ev (n := 3) ![A, pt C dd 2] f) = ev (n := 3) ![A, pt C dd 2] (pderiv C ((1 : Fin 2), i) f) := by sorry
