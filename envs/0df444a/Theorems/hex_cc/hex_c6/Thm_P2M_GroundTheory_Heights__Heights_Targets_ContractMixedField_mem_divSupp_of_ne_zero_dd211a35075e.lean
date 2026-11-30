-- Prove2me | Theorems.hex_cc.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Targets_ContractMixedField_mem_divSupp_of_ne_zero_dd211a35075e
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ContractMixedField_mem_divSupp_of_ne_zero_dd211a35075e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T04:41:11.568903+00:00
-- url     : https://prove2.me/theorems/ccc64380-6c2c-4cab-8d03-cb871c75fad5
-- title:
--   P2 M Ground Theory Heights  Heights Targets Contract Mixed Field mem div Supp of ne zero dd211a35075e: P2 M Ground Theory Heights  Heights Targets Contract Mixed Field mem div Supp of ne zero dd211a35
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Contract Mixed Field mem div Supp of ne zero dd211a35075e construction uses the P2 M Ground Theory Heights  Heights Targets Contract Mixed Field mem div Supp of ne zero dd211a35075e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/ContractMixedField.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/ContractMixedField.lean#L51-L56

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_7a.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ContractMixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Targets.ContractMixedField
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ContractMixedField_mem_divSupp_of_ne_zero_dd211a35075e {P : Ideal (MRingOver F ι)} {s : MRingOver F ι} {W : Ideal (MRingOver F ι)}
    (h : divCycle P s W ≠ 0) : W ∈ divSupp P s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ContractMixedField».«mem_divSupp_of_ne_zero» := P2M_GroundTheory_Heights__Heights_Targets_ContractMixedField_mem_divSupp_of_ne_zero_dd211a35075e
