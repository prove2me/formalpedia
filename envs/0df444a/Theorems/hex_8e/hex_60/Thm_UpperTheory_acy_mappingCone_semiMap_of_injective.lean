-- Prove2me | Theorems.hex_8e.hex_60.Thm_UpperTheory_acy_mappingCone_semiMap_of_injective
-- name    : UpperTheory.acy_mappingCone_semiMap_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:45:33.99307+00:00
-- url     : https://prove2.me/theorems/8e60418f-0fc9-5b56-a2a5-a8e03dd7b06d
-- title:
--   Upper Theory: acy mapping Cone semi Map of injective
-- statement:
--   The Upper Theory construction uses the acy mapping Cone semi Map of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyMappingConeSemiMapOfInjective.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyMappingConeSemiMapOfInjective.lean#L8-L15

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_50.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclicStatement
import Definitions.hex_ef.hex_20.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubsingletonHypercohomologyFreeOfSubsingletonCoh
import Definitions.hex_e7.hex_46.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyMiddleOfShortExact
import Definitions.hex_70.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyMappingConeSemiMapOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
set_option backward.isDefEq.respectTransparency false

theorem UpperTheory.acy_mappingCone_semiMap_of_injective :
    ∀ (R : Type) [CommRing R] (L B : Cx R), (∀ s, Injective (L.X s)) → (∀ s, Injective (B.X s)) → ∀ (ρ : SemiMap L B) (Q : Scheme.{0} → Prop) (s : ℤ), Acy Q ((mappingCone ρ.toZ).X s) := by sorry
