-- Prove2me | Theorems.hex_5f.hex_f9.Thm_GlobalTheory_T_galois_index_two_cm_conjugation
-- name    : GlobalTheory.T.galois_index_two_cm_conjugation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:50:40.672334+00:00
-- url     : https://prove2.me/theorems/5ff9c1b5-de43-5edd-8ee1-d77d05ec36a3
-- title:
--   T: galois index two cm conjugation
-- statement:
--   The T construction uses the galois index two cm conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisIndexTwoCmConjugationStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisIndexTwoCmConjugationStatement.lean#L7-L8

import Mathlib
import Definitions.hex_44.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugation
import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_69.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugationStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galois_index_two_cm_conjugation : ∀ (X : Formalism.L2.Col.Fields), X.Core → IsGalois ℚ X.E → ∃ (τ₀ : X.Tau) (H : Subgroup (X.E ≃ₐ[ℚ] X.E)) (γ : H ≃ X.Tau) (c : X.E ≃ₐ[ℚ] X.E), H.index = 2 ∧ (∀ g ∈ H, ∀ x ∈ X.Kq, g x = x) ∧ (∀ (h : H) (x : X.E), X.emb (γ h) x = X.emb τ₀ (h.1 x)) ∧ (∀ x, c x = star x) ∧ c ∉ H := by sorry
