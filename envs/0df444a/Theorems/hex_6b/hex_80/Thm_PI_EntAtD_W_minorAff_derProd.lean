-- Prove2me | Theorems.hex_6b.hex_80.Thm_PI_EntAtD_W_minorAff_derProd
-- name    : PI.EntAtD.W.minorAff_derProd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:38.940058+00:00
-- url     : https://prove2.me/theorems/6b80b8c9-65e7-50d2-a270-76ee0b7ada2a
-- title:
--   W: minor Aff der Prod
-- statement:
--   The W construction uses the minor Aff der Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/MinorAff.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/MinorAff.lean#L16-L26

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

theorem PI.EntAtD.W.minorAff_derProd {ι : Type} [DecidableEq ι] (D : Derivation R A A) (f : ι → A) (s : Finset ι) :
    D (∏ j ∈ s, f j) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by sorry
