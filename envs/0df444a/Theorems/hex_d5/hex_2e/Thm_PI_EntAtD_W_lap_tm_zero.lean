-- Prove2me | Theorems.hex_d5.hex_2e.Thm_PI_EntAtD_W_lap_tm_zero
-- name    : PI.EntAtD.W.lap_tm_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:41.587342+00:00
-- url     : https://prove2.me/theorems/d52ef364-9a97-5bdb-914b-3f9ae627408c
-- title:
--   W: lap tm zero
-- statement:
--   The W construction uses the lap tm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L264-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L264-L286

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD MvPolynomial
variable {H : Type} {N0 N1 : ℕ}

theorem PI.EntAtD.W.lap_tm_zero (t : H) (n : ℕ) :
    ∀ (L : List (ℕ × Fin N1)) (h : PolyXZ H N0 N1) (k : ℕ),
      (∀ a b, pderiv (Sum.inr ((false, t), a, b)) h = 0) →
      SDegD (fun b : Fin N1 => dRow (N0 := N0) t 0 b) k h →
      nzc L + min (z0c L) k < n → (lapT N0 N1 t ^ n) (tmL t L h) = 0 := by sorry
