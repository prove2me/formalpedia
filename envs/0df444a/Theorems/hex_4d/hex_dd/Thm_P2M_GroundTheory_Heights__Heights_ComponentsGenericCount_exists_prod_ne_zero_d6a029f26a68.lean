-- Prove2me | Theorems.hex_4d.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_prod_ne_zero_d6a029f26a68
-- name    : P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_prod_ne_zero_d6a029f26a68
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:39.335184+00:00
-- url     : https://prove2.me/theorems/4ddd9ad6-8876-5ef1-82db-e21a1bb58886
-- title:
--   P2 M Ground Theory Heights  Heights Components Generic Count exists prod ne zero d6a029f26a68: P2 M Ground Theory Heights  Heights Components Generic Count exists prod ne zero d6a029f26a68
-- statement:
--   The P2 M Ground Theory Heights  Heights Components Generic Count exists prod ne zero d6a029f26a68 construction uses the P2 M Ground Theory Heights  Heights Components Generic Count exists prod ne zero d6a029f26a68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L55-L69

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

theorem P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_prod_ne_zero_d6a029f26a68 {ι : Type*} {k : ℕ} (F : Finset ι) (p : ι → MvPolynomial (Fin k) ℂ → Prop)
    (h : ∀ i ∈ F, ∃ P, P ≠ 0 ∧ p i P) :
    ∃ Δ : MvPolynomial (Fin k) ℂ, Δ ≠ 0 ∧
      ∀ y, eval y Δ ≠ 0 → ∀ i ∈ F, ∃ P, p i P ∧ eval y P ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComponentsGenericCount».«exists_prod_ne_zero» := P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_exists_prod_ne_zero_d6a029f26a68
