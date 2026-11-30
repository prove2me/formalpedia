-- Prove2me | Theorems.hex_a5.hex_11.Thm_UpperTheory_norm_bound_of_integral_values
-- name    : UpperTheory.norm_bound_of_integral_values
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:30:10.391454+00:00
-- url     : https://prove2.me/theorems/a511b77b-b848-54e6-9bb6-e5dec7774783
-- title:
--   Upper Theory: norm bound of integral values
-- statement:
--   The Upper Theory construction uses the norm bound of integral values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/NormBoundOfIntegralValues.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/NormBoundOfIntegralValues.lean#L43-L64

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_eb.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfIsIntegral
import Definitions.hex_18.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_NormBoundOfIntegralValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.norm_bound_of_integral_values :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
        [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [FaithfulSMul O (PadicAlgCl l)],
        IsNVal O (PadicAlgCl l) (fun x => ((UpperTheory.V.Base.eO l O).toNat : ℝ) * UpperTheory.V.UnitaryThreeInertia.vl1 l x) := by sorry
