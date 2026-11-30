-- Prove2me | Theorems.hex_79.hex_90.Thm_GlobalTheory_T_entire_antilinear_lattice_periods_const
-- name    : GlobalTheory.T.entire_antilinear_lattice_periods_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T20:32:43.452811+00:00
-- url     : https://prove2.me/theorems/799094c9-9a90-4ce2-b3a7-6965d397d7c6
-- title:
--   T: entire antilinear lattice periods const
-- statement:
--   The T construction uses the entire antilinear lattice periods const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EntireAntilinearLatticePeriodsConstStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EntireAntilinearLatticePeriodsConstStatement.lean#L5-L6

import Mathlib
import Definitions.hex_27.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EntireAntilinearLatticePeriodsConst
import Definitions.hex_99.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EntireAntilinearLatticePeriodsConstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix
open scoped ContDiff BigOperators Real

theorem GlobalTheory.T.entire_antilinear_lattice_periods_const : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)), DiscreteTopology Λ → Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → ∀ (v : (Fin g → ℂ) → ℂ) (t : (Fin g → ℂ)), Differentiable ℂ v → (∀ (l : Λ) z, v (z + l) = v z + t ⬝ᵥ star (l : (Fin g → ℂ))) → t = 0 ∧ ∀ z, v z = v 0 := by sorry
