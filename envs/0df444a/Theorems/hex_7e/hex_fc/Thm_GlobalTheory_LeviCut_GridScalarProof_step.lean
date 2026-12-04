-- Prove2me | Theorems.hex_7e.hex_fc.Thm_GlobalTheory_LeviCut_GridScalarProof_step
-- name    : GlobalTheory.LeviCut.GridScalarProof.step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:46:15.393753+00:00
-- url     : https://prove2.me/theorems/7efcb282-ec50-514b-b580-7e8e67b511d8
-- title:
--   Grid Scalar Proof: step
-- statement:
--   The Grid Scalar Proof construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L121-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L121-L153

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

theorem GlobalTheory.LeviCut.GridScalarProof.step (hS : StepScalar) {N K : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {v : V} {φ : V →ₗ[ℚ] ℚ}
    (he : GlRel N e) {i j : ℕ} (hij : i < j) (hj : j < N) (hv : IsWt N e lam v) (hE : e i j v = 0)
    (hφ : ∀ x, φ (e j i x) = 0) (hl1 : lam j ≤ lam i) (hl2 : lam i ≤ lam j + K) {U : Module.End ℚ V}
    (hU : ∀ k : ℕ, 0 < k → U ((e j i ^ k) v) = 0) :
    φ (rootP (fun c d => adj (e c d)) K i j U v) * (((lam i - lam j + (j : ℤ) - (i : ℤ) : ℤ)) : ℚ) = φ (U v) := by sorry
