-- Prove2me | Theorems.hex_53.hex_6d.Thm_GlobalTheory_Mem_GaussPhase_dot_symm
-- name    : GlobalTheory.Mem.GaussPhase.dot_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T18:23:15.901884+00:00
-- url     : https://prove2.me/theorems/536d3f1f-a895-4298-bcc5-d5c97d13847e
-- title:
--   Gauss Phase: dot symm
-- statement:
--   The Gauss Phase construction uses the dot symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DifferentiableAtInvApply.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DifferentiableAtInvApply.lean#L50-L52

import Mathlib
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableAtDet
import Definitions.hex_6b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableAtInvApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GaussPhase
variable {σ : Type} [Fintype σ] [DecidableEq σ]
omit [DecidableEq σ]

theorem GlobalTheory.Mem.GaussPhase.dot_symm {S : Matrix σ σ ℂ} (hS : Sᵀ = S) (a b : σ → ℂ) :
    (S *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (S *ᵥ b) := by sorry
