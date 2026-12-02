-- Prove2me | Theorems.hex_b4.hex_44.Thm_GlobalTheory_T_exists_tensor_stabiliser_closed_SL_orbit
-- name    : GlobalTheory.T.exists_tensor_stabiliser_closed_SL_orbit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:21:22.819858+00:00
-- url     : https://prove2.me/theorems/b444375f-e1dc-4c38-b29f-be1f70923f65
-- title:
--   T: exists tensor stabiliser closed SL orbit
-- statement:
--   The T construction uses the exists tensor stabiliser closed SL orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsTensorStabiliserClosedSLOrbitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsTensorStabiliserClosedSLOrbitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorStabiliserClosedSLOrbit
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorStabiliserClosedSLOrbitStatement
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

theorem GlobalTheory.T.exists_tensor_stabiliser_closed_SL_orbit : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsQGroup Γ → SS Γ → ∃ (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℚ), (∀ g ∈ Γ, act d (fun k => ((t k : ℚ) : ℂ)) g = (fun k => ((t k : ℚ) : ℂ))) ∧ (∀ y : Matrix ι ι ℂ, y.det = 1 → act d (fun k => ((t k : ℚ) : ℂ)) y = (fun k => ((t k : ℚ) : ℂ)) → y ∈ Γ) ∧ IsClosed (orb d (fun k => ((t k : ℚ) : ℂ))) := by sorry
