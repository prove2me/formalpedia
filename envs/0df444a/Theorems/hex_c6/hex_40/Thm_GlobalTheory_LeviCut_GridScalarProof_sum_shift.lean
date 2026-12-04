-- Prove2me | Theorems.hex_c6.hex_40.Thm_GlobalTheory_LeviCut_GridScalarProof_sum_shift
-- name    : GlobalTheory.LeviCut.GridScalarProof.sum_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:46:29.43123+00:00
-- url     : https://prove2.me/theorems/c640485a-f04f-5e50-94ff-4095f99b287e
-- title:
--   Grid Scalar Proof: sum shift
-- statement:
--   The Grid Scalar Proof construction uses the sum shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L43-L46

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

theorem GlobalTheory.LeviCut.GridScalarProof.sum_shift (s : Finset ℕ) (μ : ℕ → ℤ) (c d : ℕ) :
    ∑ k ∈ s, (μ k + ((if k = c then 1 else 0) - (if k = d then 1 else 0))) =
      ∑ k ∈ s, μ k + ((if c ∈ s then 1 else 0) - (if d ∈ s then 1 else 0)) := by sorry
