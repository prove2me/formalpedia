-- Prove2me | Theorems.hex_ac.hex_a9.Thm_PI_EntAtD_W_pz_lfo
-- name    : PI.EntAtD.W.pz_lfo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:43:40.026132+00:00
-- url     : https://prove2.me/theorems/aca963ff-2c55-5c7f-9f60-8f1461c8978f
-- title:
--   W: pz lfo
-- statement:
--   The W construction uses the pz lfo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L93-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L93-L114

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

theorem PI.EntAtD.W.pz_lfo (t : H) (c : ℕ × Fin N1) (a : Fin N0) (b : Fin N1) :
    pderiv (Sum.inr ((false, t), a, b)) (lfo (N0 := N0) t c) =
      if b = c.2 then X (Sum.inl ((false, t), c.1, a)) else 0 := by sorry
