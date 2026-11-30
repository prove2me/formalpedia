-- Prove2me | Theorems.hex_cb.hex_a4.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_scalarSymmQ
-- name    : PI.UnitaryGroupMassFormula.ScalEquivGen.scalarSymmQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:01:53.594702+00:00
-- url     : https://prove2.me/theorems/cba4975d-8b74-4d2e-8f06-40ab30be76ae
-- title:
--   Scal Equiv Gen: scalar Symm Q
-- statement:
--   The Scal Equiv Gen construction uses the scalar Symm Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L360-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L360-L372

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
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}

theorem PI.UnitaryGroupMassFormula.ScalEquivGen.scalarSymmQ (hX : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j)
    (hS : IsScalar Λ F F' F'' β) : IsScalar Λ F F'' F' β.symm := by sorry
