-- Prove2me | Theorems.hex_c7.hex_f9.Thm_PI_EntAtD_W_pd_inr_X_inl
-- name    : PI.EntAtD.W.pd_inr_X_inl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:38:30.069142+00:00
-- url     : https://prove2.me/theorems/c7f952fa-d234-53f5-8de0-59a4f03f3174
-- title:
--   W: pd inr X inl
-- statement:
--   The W construction uses the pd inr X inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean#L43-L45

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

theorem PI.EntAtD.W.pd_inr_X_inl (v : (Bool × H) × Fin N0 × Fin N1) (u : (Bool × H) × ℕ × Fin N0) :
    pderiv (Sum.inr v : XZ (Bool × H) N0 N1) (X (Sum.inl u) : PolyXZ H N0 N1) = 0 := by sorry
