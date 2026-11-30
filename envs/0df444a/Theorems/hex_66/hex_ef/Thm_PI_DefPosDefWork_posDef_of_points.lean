-- Prove2me | Theorems.hex_66.hex_ef.Thm_PI_DefPosDefWork_posDef_of_points
-- name    : PI.DefPosDefWork.posDef_of_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:27:15.69153+00:00
-- url     : https://prove2.me/theorems/66efacfc-08e4-46cd-9d06-ffaade06dcf1
-- title:
--   Def Pos Def Work: pos Def of points
-- statement:
--   The Def Pos Def Work construction uses the pos Def of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PositiveDefiniteness/PositiveDefiniteSecond.lean#L49-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PositiveDefiniteness/PositiveDefiniteSecond.lean#L49-L86

import Mathlib
import Definitions.hex_4d.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PositiveDefiniteness_Development
import Definitions.hex_06.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PositiveDefiniteness_PositiveDefiniteSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.DefPosDefWork
open Matrix ComplexOrder

theorem PI.DefPosDefWork.posDef_of_points {E : Type} [Field E] (φ : E →+* ℂ) {k : ℕ} (N : Matrix (Fin k) (Fin k) ℂ)
    (hN : N.IsHermitian) (hu : IsUnit N) (hNr : (∀ t : E, (φ t).im = 0) → ∀ i j, (N i j).im = 0)
    (hpt : ∀ x : Fin k → E, 0 ≤ (star (fun i => φ (x i)) ⬝ᵥ (N *ᵥ (fun i => φ (x i)))).re) : N.PosDef := by sorry
