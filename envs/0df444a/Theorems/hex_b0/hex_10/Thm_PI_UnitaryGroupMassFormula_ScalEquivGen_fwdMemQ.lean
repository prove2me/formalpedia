-- Prove2me | Theorems.hex_b0.hex_10.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_fwdMemQ
-- name    : PI.UnitaryGroupMassFormula.ScalEquivGen.fwdMemQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:31.484244+00:00
-- url     : https://prove2.me/theorems/b0108169-2c35-52fe-aff0-54ee3d0e3640
-- title:
--   Scal Equiv Gen: fwd Mem Q
-- statement:
--   The Scal Equiv Gen construction uses the fwd Mem Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L121-L125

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
variable {r : ℕ} {T' : E} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
variable {Λ : Submodule (𝓞 E) S.V}

theorem PI.UnitaryGroupMassFormula.ScalEquivGen.fwdMemQ (h : IsAutLam S Λ β) {x : S.V} (hx : x ∈ Λ) : β x ∈ Λ := by sorry
