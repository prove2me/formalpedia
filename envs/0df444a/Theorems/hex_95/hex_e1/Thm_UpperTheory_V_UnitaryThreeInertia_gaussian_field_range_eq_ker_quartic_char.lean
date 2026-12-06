-- Prove2me | Theorems.hex_95.hex_e1.Thm_UpperTheory_V_UnitaryThreeInertia_gaussian_field_range_eq_ker_quartic_char
-- name    : UpperTheory.V.UnitaryThreeInertia.gaussian_field_range_eq_ker_quartic_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:42:18.425999+00:00
-- url     : https://prove2.me/theorems/95e1949a-f7a3-5f44-a7fe-1f72ac4f15eb
-- title:
--   Unitary Three Inertia: gaussian field range eq ker quartic char
-- statement:
--   The Unitary Three Inertia construction uses the gaussian field range eq ker quartic char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/GaussianFieldRangeEqKerQuarticChar.lean#L80-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/GaussianFieldRangeEqKerQuarticChar.lean#L80-L134

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_8d.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GaussianFieldRangeEqKerQuarticChar
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.gaussian_field_range_eq_ker_quartic_char :
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K), IsQi K) ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsScalarTower ℚ K Ω], IsQi K →
      (Base.galEmb ℚ K Ω).range = (eta4 Ω).ker ∧ discr K = -4 := by sorry
