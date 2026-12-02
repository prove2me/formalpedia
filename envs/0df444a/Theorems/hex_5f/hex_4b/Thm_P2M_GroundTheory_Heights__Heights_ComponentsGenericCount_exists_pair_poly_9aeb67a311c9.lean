-- Prove2me | Theorems.hex_5f.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_pair_poly_9aeb67a311c9
-- name    : P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_pair_poly_9aeb67a311c9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:39.290968+00:00
-- url     : https://prove2.me/theorems/5f4bb021-6df3-576c-8246-31c6d412051c
-- title:
--   P2 M Ground Theory Heights  Heights Components Generic Count exists pair poly 9aeb67a311c9: P2 M Ground Theory Heights  Heights Components Generic Count exists pair poly 9aeb67a311c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Components Generic Count exists pair poly 9aeb67a311c9 construction uses the P2 M Ground Theory Heights  Heights Components Generic Count exists pair poly 9aeb67a311c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L13-L29

import Mathlib
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_e8.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PComponentsPairPoly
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Matrix ComplexSets
open GroundTheory.Heights₂.Heights.ComponentsGenericCount

theorem P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_pair_poly_9aeb67a311c9 {n d : ℕ} (J J' : Ideal (MvPolynomial (Fin n) ℂ)) (A : Matrix (Fin d) (Fin n) ℂ)
    (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hJJ' : ¬ J' ≤ J) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧ ∀ x ∈ zeroSet J, x ∈ zeroSet J' → eval (A *ᵥ x) c = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComponentsGenericCount».«exists_pair_poly» := P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_pair_poly_9aeb67a311c9
