-- Prove2me | Theorems.hex_74.hex_ec.Thm_GlobalTheory_T_exists_det_line_coordinate_iso
-- name    : GlobalTheory.T.exists_det_line_coordinate_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:14.567149+00:00
-- url     : https://prove2.me/theorems/74ec3b23-b496-4133-90cb-7417e76deefb
-- title:
--   T: exists det line coordinate iso
-- statement:
--   The T construction uses the exists det line coordinate iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDetLineCoordinateIsoStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDetLineCoordinateIsoStatement.lean#L7-L8

import Mathlib
import Definitions.hex_51.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetLineCoordinateIso
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_4a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetLineCoordinateIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_det_line_coordinate_iso : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h N : ℕ) (ρ : Λ → Matrix (Fin h) (Fin h) O) (σ : Λ →+* O) (q : eig C ρ σ ≃ₗ[C] (Fin N → C)), (∀ x, x ∈ quotLattice C ρ σ ↔ ∀ i, q x i ∈ (algebraMap O C).range) → ∃ δ : detLine C ρ σ N ≃ₗ[C] C, (∀ x : Fin N → eig C ρ σ, δ (exteriorPower.ιMulti C N x) = (Matrix.of fun i => q (x i)).det) ∧ ∀ w, w ∈ detLattice C ρ σ N ↔ δ w ∈ (algebraMap O C).range := by sorry
