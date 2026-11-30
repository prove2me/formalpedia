-- Prove2me | Theorems.hex_99.hex_e4.Thm_PI_UnitaryGroupMassFormula_UsCompose_bd_step
-- name    : PI.UnitaryGroupMassFormula.UsCompose.bd_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T06:05:44.949017+00:00
-- url     : https://prove2.me/theorems/99e4c95f-66a5-5ae8-be8c-e5b9776f712c
-- title:
--   Us Compose: bd step
-- statement:
--   The Us Compose construction uses the bd step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentComposition/Development.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentComposition/Development.lean#L39-L56

import Definitions.hex_14.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_StepOne
import Definitions.hex_fd.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
open scoped ComplexConjugate
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UsCompose
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.U Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem PI.UnitaryGroupMassFormula.UsCompose.bd_step (hP : DegDP) (hD : DegD) {k j ρ κ ℓ : ℕ} {X : Mat k (j + ρ)} (hX : inLie k (j + ρ) X)
    {L : FS k (j + ρ)} (h : Bd k j ρ κ ℓ L) : Bd k j ρ (κ + j) (ℓ + 1) (step k j ρ X L) := by sorry
