-- Prove2me | Theorems.hex_d3.hex_e5.Thm_GlobalTheory_SteepMult_phiN_apply
-- name    : GlobalTheory.SteepMult.phiN_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:22:01.507666+00:00
-- url     : https://prove2.me/theorems/d3e52995-07af-5040-b865-63c925863adf
-- title:
--   Steep Mult: phi N apply
-- statement:
--   The Steep Mult construction uses the phi N apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrActApply.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrActApply.lean#L106-L108

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.SteepMult
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SteepMult.phiN_apply (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V) (k : ℕ) (Ψ : (Fin k → NC R S) → N) :
    phiN act N k Ψ = ∑ g, word act g (Ψ g) := by sorry
