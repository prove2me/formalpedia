-- Prove2me | Theorems.hex_7a.hex_e7.Thm_PI_UnitaryGroupMassFormula_CntFormula_pair_basis
-- name    : PI.UnitaryGroupMassFormula.CntFormula.pair_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:55:30.343385+00:00
-- url     : https://prove2.me/theorems/7ae76b50-740b-563f-b0cc-6436e2c9e15c
-- title:
--   Cnt Formula: pair basis
-- statement:
--   The Cnt Formula construction uses the pair basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DoubleSumEqDotProduct.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DoubleSumEqDotProduct.lean#L18-L26

import Mathlib
import Definitions.hex_23.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
import Definitions.hex_c9.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DoubleSumEqDotProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel Matrix
variable {F : Type} [Field F]

theorem PI.UnitaryGroupMassFormula.CntFormula.pair_basis {n : ℕ} (b : Module.Basis (Fin n) F (Fin n → F)) (A : Matrix (Fin n) (Fin n) F)
    (u w : Fin n → F) : u ⬝ᵥ (A *ᵥ w) = b.equivFun u ⬝ᵥ (qmat b A *ᵥ w) := by sorry
