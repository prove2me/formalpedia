-- Prove2me | Theorems.hex_78.hex_88.Thm_GlobalTheory_CasimirBound_finrank_map_add_inf_ker
-- name    : GlobalTheory.CasimirBound.finrank_map_add_inf_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:11:25.791453+00:00
-- url     : https://prove2.me/theorems/7888c264-2610-5db1-b107-35e59d5506d5
-- title:
--   Casimir Bound: finrank map add inf ker
-- statement:
--   The Casimir Bound construction uses the finrank map add inf ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLowerBoundOnStableSubspace.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLowerBoundOnStableSubspace.lean#L28-L34

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_af.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
noncomputable section
open GlobalTheory GlobalTheory.CasimirBound
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}

theorem GlobalTheory.CasimirBound.finrank_map_add_inf_ker [FiniteDimensional ℂ W] (U : Submodule ℂ W) (f : Module.End ℂ W) :
    Module.finrank ℂ (U.map f) + Module.finrank ℂ (U ⊓ LinearMap.ker f : Submodule ℂ W) =
      Module.finrank ℂ U := by sorry
