-- Prove2me | Theorems.hex_74.hex_c4.Thm_GlobalTheory_SteepMult_tAct_mem_iSup_wtSub
-- name    : GlobalTheory.SteepMult.tAct_mem_iSup_wtSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:22:00.56093+00:00
-- url     : https://prove2.me/theorems/74c42fd5-b302-5b7c-ab5d-c38dd011f12b
-- title:
--   Steep Mult: t Act mem i Sup wt Sub
-- statement:
--   The Steep Mult construction uses the t Act mem i Sup wt Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionWeightDecomposition.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionWeightDecomposition.lean#L46-L58

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_fe.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionWeightDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult

theorem GlobalTheory.SteepMult.tAct_mem_iSup_wtSub (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (hW : ∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ)
    (Ψ : (Fin k → NC R S) → W) : Ψ ∈ ⨆ μ : Ix R S → ℚ, wtSub (tAct k actW) μ := by sorry
