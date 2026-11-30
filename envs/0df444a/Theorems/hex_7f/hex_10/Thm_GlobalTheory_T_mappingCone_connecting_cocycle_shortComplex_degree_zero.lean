-- Prove2me | Theorems.hex_7f.hex_10.Thm_GlobalTheory_T_mappingCone_connecting_cocycle_shortComplex_degree_zero
-- name    : GlobalTheory.T.mappingCone_connecting_cocycle_shortComplex_degree_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:15.001485+00:00
-- url     : https://prove2.me/theorems/7f10ffbd-2373-547e-a42b-0a29eef8949b
-- title:
--   T: mapping Cone connecting cocycle short Complex degree zero
-- statement:
--   The T construction uses the mapping Cone connecting cocycle short Complex degree zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeConnectingCocycleShortComplexDegreeZeStatement.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeConnectingCocycleShortComplexDegreeZeStatement.lean#L8-L17

import Mathlib
import Definitions.hex_db.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeConnectingCocycleShortComplexDegreeZe
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_23.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeConnectingCocycleShortComplexDegreeZeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mappingCone_connecting_cocycle_shortComplex_degree_zero : ∀ (R : Type) [CommRing R] (S : ShortComplex (Shv R))
    (hc : (CochainComplex.singleFunctor (Shv R) 0).map S.f ≫ resAug S.X₂ = resAug S.X₁ ≫ resMap R S.f)
    (φ : S.X₂ ⟶ (res R S.X₁).X 0) (ψ : S.X₃ ⟶ (res R S.X₁).X 1),
    S.f ≫ φ = resι R S.X₁ → S.g ≫ ψ = φ ≫ (res R S.X₁).d 0 1 →
    ∀ w : Cocycle (sgl S.X₃) (res R S.X₁) 1, sglι S.X₃ ≫ w.1.v 0 1 (zero_add 1) = ψ →
    CohomologyClass.mk (zcomp (Cocycle.ofHom (mappingCone.map _ (resMap R S.f) (resAug S.X₁) (resAug S.X₂) hc))
        (mappingCone.fst (resMap R S.f)) (zero_add 1)) =
      CohomologyClass.mk (zcomp (Cocycle.ofHom
        (mappingCone.descShortComplex (S.map (CochainComplex.singleFunctor (Shv R) 0)))) w (zero_add 1)) := by sorry
