-- Prove2me | Theorems.hex_db.hex_47.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_thLeQ
-- name    : PI.UnitaryGroupMassFormula.ScalEquivGen.thLeQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:33:01.357249+00:00
-- url     : https://prove2.me/theorems/db47d81a-0b4b-5d09-b905-eb66c6c714e4
-- title:
--   Scal Equiv Gen: th Le Q
-- statement:
--   The Scal Equiv Gen construction uses the th Le Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L223-L226

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r k : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'} {β γ : S.V ≃ₗ[E] S.V}

theorem PI.UnitaryGroupMassFormula.ScalEquivGen.thLeQ : Th Λ F F' F'' β ≤ Hp Λ F F' := by sorry
