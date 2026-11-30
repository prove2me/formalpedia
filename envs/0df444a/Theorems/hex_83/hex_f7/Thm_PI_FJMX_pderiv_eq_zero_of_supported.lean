-- Prove2me | Theorems.hex_83.hex_f7.Thm_PI_FJMX_pderiv_eq_zero_of_supported
-- name    : PI.FJMX.pderiv_eq_zero_of_supported
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:51:49.116343+00:00
-- url     : https://prove2.me/theorems/83f75029-8e3b-46c8-bd63-0ad9d5e9e061
-- title:
--   FJMX: pderiv eq zero of supported
-- statement:
--   The FJMX construction uses the pderiv eq zero of supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockJointMultiplicity/ExistGen.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockJointMultiplicity/ExistGen.lean#L144-L148

import Mathlib
import Definitions.hex_f7.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockJointMultiplicity_ExistGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open PI PI.FJMX
variable {R : Type*} [CommRing R] {σ : Type*}

theorem PI.FJMX.pderiv_eq_zero_of_supported {S : Set σ} {f : MvPolynomial σ R} (hf : f ∈ supported R S)
    {v : σ} (hv : v ∉ S) : pderiv v f = 0 := by sorry
