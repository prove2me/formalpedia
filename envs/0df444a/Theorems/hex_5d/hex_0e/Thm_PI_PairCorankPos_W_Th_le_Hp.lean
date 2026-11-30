-- Prove2me | Theorems.hex_5d.hex_0e.Thm_PI_PairCorankPos_W_Th_le_Hp
-- name    : PI.PairCorankPos.W.Th_le_Hp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:09.019054+00:00
-- url     : https://prove2.me/theorems/5d0e16ab-2c6a-47b7-8272-380c1b717b9c
-- title:
--   W: Th le Hp
-- statement:
--   The W construction uses the Th le Hp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/FinrankOrthAddLe.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PairCorankPositivity/FinrankOrthAddLe.lean#L114-L120

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_26.hex_9f.Def_Lemmata_GeneralBFactLeftAlt_Imports
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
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
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.PairCorankPos.W.Th_le_Hp {S : HSpace E} {r : ℕ} {T T' : E} (Λ : Submodule (𝓞 E) S.V)
    (F : LFlag S r T) (F' F'' : LFlag S r T') (β : S.V ≃ₗ[E] S.V) :
    Th Λ F F' F'' β ≤ Hp Λ F F' := by sorry
