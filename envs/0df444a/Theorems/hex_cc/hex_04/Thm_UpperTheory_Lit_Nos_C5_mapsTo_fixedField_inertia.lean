-- Prove2me | Theorems.hex_cc.hex_04.Thm_UpperTheory_Lit_Nos_C5_mapsTo_fixedField_inertia
-- name    : UpperTheory.Lit.Nos.C5.mapsTo_fixedField_inertia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:14.153364+00:00
-- url     : https://prove2.me/theorems/cc047b23-5a72-558d-9248-ba2f04698edf
-- title:
--   C5: maps To fixed Field inertia
-- statement:
--   The C5 construction uses the maps To fixed Field inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/HasGoodReductionOfInertiaFixed.lean#L25-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/HasGoodReductionOfInertiaFixed.lean#L25-L54

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCongrOfResidueFixedByDecompositionStatement
import Definitions.hex_e3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingFixedFieldInertiaStatement
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOfValuationRingFixedFieldInertiaStatement
import Definitions.hex_de.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_ExistsSchemeModelDescentUnramified
import Definitions.hex_a3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGoodReductionOfUnramifiedAbelianSchemeModelStatement
import Definitions.hex_7c.hex_3c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInertiaFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory

theorem UpperTheory.Lit.Nos.C5.mapsTo_fixedField_inertia : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (V : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), σ • V = V → ∀ x ∈ IntermediateField.fixedField (inertia K V), σ x ∈ IntermediateField.fixedField (inertia K V) := by sorry
