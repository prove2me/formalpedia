-- Prove2me | Theorems.hex_b3.hex_e5.Thm_GlobalTheory_LeviCut_GridScalarProof_mem_vanSub
-- name    : GlobalTheory.LeviCut.GridScalarProof.mem_vanSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:22:22.215669+00:00
-- url     : https://prove2.me/theorems/b3e5a44c-dafe-5b69-9cff-7eef10aaaca7
-- title:
--   Grid Scalar Proof: mem van Sub
-- statement:
--   The Grid Scalar Proof construction uses the mem van Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L25-L27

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

theorem GlobalTheory.LeviCut.GridScalarProof.mem_vanSub {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {s : Finset ℕ} {U : Module.End ℚ V} :
    U ∈ vanSub N e lam s ↔ ∀ (μ : ℕ → ℤ) (x : V), IsWt N e μ x → ∑ c ∈ s, μ c < ∑ c ∈ s, lam c → U x = 0 := by sorry
