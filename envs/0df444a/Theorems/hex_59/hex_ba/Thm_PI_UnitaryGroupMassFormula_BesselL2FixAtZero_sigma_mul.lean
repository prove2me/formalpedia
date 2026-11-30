-- Prove2me | Theorems.hex_59.hex_ba.Thm_PI_UnitaryGroupMassFormula_BesselL2FixAtZero_sigma_mul
-- name    : PI.UnitaryGroupMassFormula.BesselL2FixAtZero.sigma_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:49:03.136373+00:00
-- url     : https://prove2.me/theorems/59ba2604-6b46-46fc-98a6-b204486fd76d
-- title:
--   Bessel L2 Fix At Zero: sigma mul
-- statement:
--   The Bessel L2 Fix At Zero construction uses the sigma mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BesselSquareIntegrable/SigmaMul.lean#L53-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BesselSquareIntegrable/SigmaMul.lean#L53-L87

import Mathlib
import Definitions.hex_26.hex_08.Def_Formalism_PeriodIntegrals_BesselL2FixAtZero
import Definitions.hex_af.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselSquareIntegrable_SigmaMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BesselL2FixAtZero
open MeasureTheory Matrix
open scoped InnerProductSpace
open PI.UpqRep PI.BesselL2FixAtZero

theorem PI.UnitaryGroupMassFormula.BesselL2FixAtZero.sigma_mul {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsDSHpk k r ε lam σ) {a b : Mat k r}
    (ha : a ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) (hb : b ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) :
    σ (a * b) = (σ a).comp (σ b) := by sorry
