-- Prove2me | Theorems.hex_92.hex_86.Thm_P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thLe__Q_5a60f561c12f
-- name    : P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thLe__Q_5a60f561c12f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:50.51589+00:00
-- url     : https://prove2.me/theorems/9286ec5b-08fd-5d72-a1b1-ff09491597f0
-- title:
--   P2 M PI Unitary Group Mass Formula Scal Equiv Gen th Le  Q 5a60f561c12f: P2 M PI Unitary Group Mass Formula Scal Equiv Gen th Le  Q 5a60f561c12f
-- statement:
--   The P2 M PI Unitary Group Mass Formula Scal Equiv Gen th Le  Q 5a60f561c12f construction uses the P2 M PI Unitary Group Mass Formula Scal Equiv Gen th Le  Q 5a60f561c12f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L228-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGeneral/ScalarFactorEqOneOfLe.lean#L228-L231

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

theorem P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thLe__Q_5a60f561c12f : Th'' Λ F F' F'' β ≤ Hp Λ F F'' := by sorry

alias «PI».«UnitaryGroupMassFormula».«ScalEquivGen».«thLe''Q» := P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thLe__Q_5a60f561c12f
