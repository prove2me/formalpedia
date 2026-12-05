-- Prove2me | Theorems.hex_b6.hex_21.Thm_GlobalTheory_LeviCut_GridScalarProof_grid_scalar
-- name    : GlobalTheory.LeviCut.GridScalarProof.grid_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:22:13.985759+00:00
-- url     : https://prove2.me/theorems/b6219671-5742-5c67-912b-4cac23d6805a
-- title:
--   Grid Scalar Proof: grid scalar
-- statement:
--   The Grid Scalar Proof construction uses the grid scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L234-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L234-L247

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.GridScalarProof.grid_scalar (hS : StepScalar) {a b K : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {v : V}
    {φ : V →ₗ[ℚ] ℚ} (he : GlRel (a + b) e) (hD : Dom (a + b) e lam) (hv : IsWt (a + b) e lam v)
    (hij : ∀ i j : ℕ, i < j → j < a + b → e i j v = 0 ∧ (∀ x, φ (e j i x) = 0) ∧ lam j ≤ lam i ∧ lam i ≤ lam j + K)
    {T : Module.End ℚ V} (hT : T ∈ vanSub (a + b) e lam (Finset.range a)) :
    ∀ t, t ≤ a → φ (gridP (fun c d => adj (e c d)) K a b t T v) *
      ∏ i ∈ Finset.range t, ∏ j ∈ Finset.Ico a (a + b), (((lam i - lam j + (j : ℤ) - (i : ℤ) : ℤ)) : ℚ) = φ (T v) := by sorry
