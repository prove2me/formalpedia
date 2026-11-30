-- Prove2me | Theorems.hex_d1.hex_35.Thm_GroundTheory_Automorphic_Parabolic_prod_character_identity
-- name    : GroundTheory.Automorphic.Parabolic.prod_character_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:48:51.257414+00:00
-- url     : https://prove2.me/theorems/d1357921-6eb4-4d7b-84aa-1a76ebb12826
-- title:
--   Parabolic: prod character identity
-- statement:
--   The Parabolic construction uses the prod character identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L70-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L70-L98

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
open scoped NNReal
open Measures
variable {n : ℕ}

theorem GroundTheory.Automorphic.Parabolic.prod_character_identity (γ δ : Fin n → ℕ) (m : Fin n → ℝ≥0) (hm : ∀ i, m i ≠ 0) :
    (∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2 ∧ δ p.2 < δ p.1}, m s.1.1 / m s.1.2) ^ 2 *
        (∏ s : {p : Fin n × Fin n // δ p.1 < δ p.2}, m s.1.1 / m s.1.2) *
        (∏ s : {p : Fin n × Fin n // δ p.1 = δ p.2 ∧ γ p.1 < γ p.2}, m s.1.1 / m s.1.2) =
      (∏ s : {p : Fin n × Fin n // γ p.1 = γ p.2 ∧ δ p.1 < δ p.2}, m s.1.1 / m s.1.2) *
        (∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2}, m s.1.1 / m s.1.2) := by sorry
