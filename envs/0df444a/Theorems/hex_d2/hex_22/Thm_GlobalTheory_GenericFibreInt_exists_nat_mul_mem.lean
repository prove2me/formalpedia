-- Prove2me | Theorems.hex_d2.hex_22.Thm_GlobalTheory_GenericFibreInt_exists_nat_mul_mem
-- name    : GlobalTheory.GenericFibreInt.exists_nat_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:14:12.278233+00:00
-- url     : https://prove2.me/theorems/d222711f-4c0f-5220-8173-feada386a9e6
-- title:
--   Generic Fibre Int: exists nat mul mem
-- statement:
--   The Generic Fibre Int construction uses the exists nat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralMultipleExtension.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralMultipleExtension.lean#L16-L31

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_52.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralMultipleExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_91.hex_ca.Thm_GlobalTheory_NatMulMemUnitaryExistence_exists_nat_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.GenericFibreInt

theorem GlobalTheory.GenericFibreInt.exists_nat_mul_mem (F : Type) [Field F] [NumberField F] (c : F) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ o : 𝓞 F, (N : F) * c = algebraMap (𝓞 F) F o := by sorry
