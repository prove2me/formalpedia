-- Prove2me | Theorems.hex_52.hex_4e.Thm_GlobalTheory_T_nsq_act_le_of_isSiegel_of_entries_zero_or_ge
-- name    : GlobalTheory.T.nsq_act_le_of_isSiegel_of_entries_zero_or_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:07:20.820524+00:00
-- url     : https://prove2.me/theorems/524e94c6-2949-5ad2-bf9b-a74b9cedfb55
-- title:
--   T: nsq act le of is Siegel of entries zero or ge
-- statement:
--   The T construction uses the nsq act le of is Siegel of entries zero or ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/BorelHarishChandraStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/BorelHarishChandraStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nsq_act_le_of_isSiegel_of_entries_zero_or_ge : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] (m : ℕ) (d : Fin m → ℕ) (v : TIdx ι d → ℂ), (∀ C : ℝ, ∃ C' : ℝ, ∀ y : Matrix ι ι ℂ, y.det = 1 → nsq (act d v y) ≤ C → ∃ h : Matrix ι ι ℂ, h.det = 1 ∧ act d v h = v ∧ ∀ i j, ‖(h * y) i j‖ ≤ C') → (∀ g : Matrix ι ι ℂ, g.det = 1 → act d v g = v → act d v gᴴ = v) → ∀ C c : ℝ, 0 < c → ∃ C' : ℝ, ∀ (k : Matrix ι ι ℝ) (a : ι → ℝ) (n : Matrix ι ι ℝ), IsSiegel C k a n → (∀ j, act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ))) j = 0 ∨ c ≤ ‖act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ))) j‖) → nsq (act d v ((k * diagonal a * n).map (fun r : ℝ => (r : ℂ)))) ≤ C' := by sorry
