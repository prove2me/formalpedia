-- Prove2me | Theorems.hex_89.hex_05.Thm_UpperTheory_isCovering_pair_of_isOpenImmersion_of_jointly_surjective
-- name    : UpperTheory.isCovering_pair_of_isOpenImmersion_of_jointly_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:39:57.006698+00:00
-- url     : https://prove2.me/theorems/8905abc9-b0c8-5d0a-9937-5d75ed5212f5
-- title:
--   Upper Theory: is Covering pair of is Open Immersion of jointly surjective
-- statement:
--   The Upper Theory construction uses the is Covering pair of is Open Immersion of jointly surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsCoveringPairOfIsOpenImmersionOfJointlySurjecti.lean#L62-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsCoveringPairOfIsOpenImmersionOfJointlySurjecti.lean#L62-L80

import Mathlib
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExactStatement
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCechNerveAugmentationIso
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_a7.hex_37.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCoveringPairOfIsOpenImmersionOfJointlySurjecti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open UpperTheory.CoverSieveFree

theorem UpperTheory.isCovering_pair_of_isOpenImmersion_of_jointly_surjective :
    ∀ (R : Type) [CommRing R] {Y A B : Scheme.{0}} (a : A ⟶ Y) (b : B ⟶ Y), IsOpenImmersion a → IsOpenImmersion b →
       (∀ y : Y, y ∈ Set.range a ∨ y ∈ Set.range b) → Cover2 R (sch.map a) (sch.map b) := by sorry
