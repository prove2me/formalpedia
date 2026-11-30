-- Prove2me | Theorems.hex_4b.hex_6f.Thm_PI_UnitaryApproxFinWork_ea_finite_bad
-- name    : PI.UnitaryApproxFinWork.ea_finite_bad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:30:59.518869+00:00
-- url     : https://prove2.me/theorems/4b6fd466-415f-4f3a-b3d6-b4237faacb13
-- title:
--   Unitary Approx Fin Work: ea finite bad
-- statement:
--   The Unitary Approx Fin Work construction uses the ea finite bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryApproximation/EigenvalueAvoidance.lean#L10-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryApproximation/EigenvalueAvoidance.lean#L10-L46

import Mathlib
import Definitions.hex_42.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryApproximation_WeakApproxF
import Definitions.hex_b2.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryApproximation_EigenvalueAvoidance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open PI PI.UnitaryApproxFinWork

theorem PI.UnitaryApproxFinWork.ea_finite_bad {E R : Type*} [Field E] [CommRing R] (ι : E →+* R)
    {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix n n R) (m : Ideal R) [m.IsMaximal] :
    {μ : E | (1 + ι μ • g).det ∈ m}.Finite := by sorry
