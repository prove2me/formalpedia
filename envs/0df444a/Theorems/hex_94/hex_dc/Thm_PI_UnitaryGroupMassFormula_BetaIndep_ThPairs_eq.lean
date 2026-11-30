-- Prove2me | Theorems.hex_94.hex_dc.Thm_PI_UnitaryGroupMassFormula_BetaIndep_ThPairs_eq
-- name    : PI.UnitaryGroupMassFormula.BetaIndep.ThPairs_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:18.989449+00:00
-- url     : https://prove2.me/theorems/94dc6876-5624-59f3-950e-5e491cf4b1cd
-- title:
--   Beta Indep: Th Pairs eq
-- statement:
--   The Beta Indep construction uses the Th Pairs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaIndependence/YliftLeOrth.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaIndependence/YliftLeOrth.lean#L41-L57

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' F'' : LFlag S r T')
  (β₁ β₂ : S.V ≃ₗ[E] S.V)

theorem PI.UnitaryGroupMassFormula.BetaIndep.ThPairs_eq (hΛ : Submodule.IsLattice E Λ)
    (H : ∀ v ∈ orth S (Xsp F'), β₁ v - β₂ v ∈ Xsp F'') :
    ThPairs Λ F F' F'' β₁ = ThPairs Λ F F' F'' β₂ := by sorry
