-- Prove2me | Theorems.hex_58.hex_80.Thm_GlobalTheory_WildAdditive_not_isUnit_natCast
-- name    : GlobalTheory.WildAdditive.not_isUnit_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:24:16.209643+00:00
-- url     : https://prove2.me/theorems/588035de-db47-5cfd-bc95-300ee98cf7e2
-- title:
--   Wild Additive: not is Unit nat Cast
-- statement:
--   The Wild Additive construction uses the not is Unit nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildInertiaKilledByAdditiveLocallyConstant.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildInertiaKilledByAdditiveLocallyConstant.lean#L9-L23

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_57.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildInertiaKilledByAdditiveLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.WildAdditive

theorem GlobalTheory.WildAdditive.not_isUnit_natCast (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Nontrivial O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] : ¬ IsUnit (l : O) := by sorry
