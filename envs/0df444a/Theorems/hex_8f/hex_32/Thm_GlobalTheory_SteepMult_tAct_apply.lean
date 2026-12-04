-- Prove2me | Theorems.hex_8f.hex_32.Thm_GlobalTheory_SteepMult_tAct_apply
-- name    : GlobalTheory.SteepMult.tAct_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:21:54.40039+00:00
-- url     : https://prove2.me/theorems/8f32b916-6044-5700-819b-3ab493a5fa73
-- title:
--   Steep Mult: t Act apply
-- statement:
--   The Steep Mult construction uses the t Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrActApply.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrActApply.lean#L43-L46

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

theorem GlobalTheory.SteepMult.tAct_apply (k : ℕ) (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Z : Mat R S) (Ψ : (Fin k → NC R S) → W)
    (g : Fin k → NC R S) :
    tAct k actW Z Ψ g = actW Z (Ψ g) + ∑ i, ∑ x, adP Z (g i) x • Ψ (Function.update g i x) := by sorry
