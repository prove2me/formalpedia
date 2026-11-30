-- Prove2me | Theorems.hex_d2.hex_c7.Thm_PIW_ENSpec_free_homog
-- name    : PIW.ENSpec.free_homog
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:47:29.428601+00:00
-- url     : https://prove2.me/theorems/d2c79893-f3bd-4cbb-9f22-d0597c1fca31
-- title:
--   ENSpec: free homog
-- statement:
--   The ENSpec construction uses the free homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/EagonNorthcottComplex/WregOfSubsingleton.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/EagonNorthcottComplex/WregOfSubsingleton.lean#L93-L97

import Mathlib
import Definitions.hex_5c.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EagonNorthcottComplex_StSpecOf
import Definitions.hex_08.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EagonNorthcottComplex_WregOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open PIW PIW.ENSpec
open MvPolynomial RingTheory.Sequence
open scoped Pointwise
variable {R : Type u} [CommRing R] {D : ℕ}
local notation "𝔛" => Ideal.span (Set.range (MvPolynomial.X : Fin D → MvPolynomial (Fin D) R))

theorem PIW.ENSpec.free_homog (a : ℕ) : Module.Free R (homogeneousSubmodule (Fin D) R a) := by sorry
