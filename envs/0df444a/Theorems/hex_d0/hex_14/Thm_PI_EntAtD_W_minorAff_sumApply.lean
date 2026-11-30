-- Prove2me | Theorems.hex_d0.hex_14.Thm_PI_EntAtD_W_minorAff_sumApply
-- name    : PI.EntAtD.W.minorAff_sumApply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:43:02.113461+00:00
-- url     : https://prove2.me/theorems/d014fde8-288e-5b21-92ac-6f2aa242cf60
-- title:
--   W: minor Aff sum Apply
-- statement:
--   The W construction uses the minor Aff sum Apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/MinorAff.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/MinorAff.lean#L44-L49

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_59.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_MinorAff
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
open PI.EntAtD
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem PI.EntAtD.W.minorAff_sumApply {ι : Type} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (x : A) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by sorry
