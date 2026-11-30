-- Prove2me | Theorems.hex_a0.hex_57.Thm_PI_TwChrOne_Pf_hI_of
-- name    : PI.TwChrOne.Pf.hI_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:41:57.331183+00:00
-- url     : https://prove2.me/theorems/a057c298-44c7-49fe-85f5-7b0ade0c18d4
-- title:
--   Pf: h I of
-- statement:
--   The Pf construction uses the h I of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedCharacterOne/IsIntegralAtSuperdiagonalSum.lean#L257-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedCharacterOne/IsIntegralAtSuperdiagonalSum.lean#L257-L259

import Definitions.hex_12.hex_d7.Def_Formalism_PeriodIntegrals_TwChrOne
import Definitions.hex_c2.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedCharacterOne_IsIntegralAtSuperdiagonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwChrOne PI.TwChrOne.Pf
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
variable {n : ℕ}
variable {kj N c : ℕ}

theorem PI.TwChrOne.Pf.hI_of {r : Sp E (N + c) ≃ₗ[E] Sp E (N + c)} (hr : r ∈ LocE.JQ P (Ideal.absNorm P.asIdeal) kj N c) :
    ∀ (j : ℕ) i, IntAt P (r (Loc.eN E (N + c) j) i) := by sorry
