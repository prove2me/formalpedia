-- Prove2me | Theorems.hex_59.hex_bd.Thm_GlobalTheory_frobenius_orbit_positions_comm
-- name    : GlobalTheory.frobenius_orbit_positions_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:47.253816+00:00
-- url     : https://prove2.me/theorems/59bd23d4-7471-58bb-ab6b-dcf53c6d4bc0
-- title:
--   Global Theory: frobenius orbit positions comm
-- statement:
--   The Global Theory construction uses the frobenius orbit positions comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CosetDecompositionEvenOrder.lean#L15-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CosetDecompositionEvenOrder.lean#L15-L141

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_f1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CosetDecompositionEvenOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.frobenius_orbit_positions_comm (G : Type) [CommGroup G] [Finite G] (H : Subgroup G) (φ c : G)
    (hH : H.index = 2) (hφ : φ ∉ H) (hc : c ∉ H) (hcc : c * c = 1) (hcZ : c ∉ Subgroup.zpowers φ) :
    2 ≤ orderOf φ ∧ Even (orderOf φ) ∧ ∃ (N : ℕ) (g : Fin N → G) (pos : (Σ _ : Fin N, Fin (orderOf φ)) ≃ H), 0 < N ∧ (∀ v s, (pos ⟨v, s⟩ : G) = φ ^ s.val * g v * c ^ s.val) ∧ (∀ v v', g v' * (g v)⁻¹ ∈ Subgroup.zpowers φ → v = v') ∧ (∀ v v', g v' * c * (g v)⁻¹ ∉ Subgroup.zpowers φ) ∧ ∀ x : G, ∃ v, g v * x⁻¹ ∈ Subgroup.zpowers φ ∨ g v * c * x⁻¹ ∈ Subgroup.zpowers φ := by sorry
