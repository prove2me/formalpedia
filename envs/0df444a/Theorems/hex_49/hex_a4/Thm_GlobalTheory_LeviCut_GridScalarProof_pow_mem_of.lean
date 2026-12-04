-- Prove2me | Theorems.hex_49.hex_a4.Thm_GlobalTheory_LeviCut_GridScalarProof_pow_mem_of
-- name    : GlobalTheory.LeviCut.GridScalarProof.pow_mem_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:45:54.984386+00:00
-- url     : https://prove2.me/theorems/49a4d914-8e32-57a8-84ac-e16e4f88c38d
-- title:
--   Grid Scalar Proof: pow mem of
-- statement:
--   The Grid Scalar Proof construction uses the pow mem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L61-L65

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

theorem GlobalTheory.LeviCut.GridScalarProof.pow_mem_of {M : Type} [AddCommGroup M] [Module ℚ M] {S : Submodule ℚ M} {P : Module.End ℚ M}
    (hP : ∀ U ∈ S, P U ∈ S) (k : ℕ) : ∀ U ∈ S, (P ^ k) U ∈ S := by sorry
