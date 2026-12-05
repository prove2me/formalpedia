-- Prove2me | Theorems.hex_92.hex_5b.Thm_GlobalTheory_SteepMult_CasDom_casK_form
-- name    : GlobalTheory.SteepMult.CasDom.casK_form
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:56.596531+00:00
-- url     : https://prove2.me/theorems/925bbbd9-07dd-5410-87cf-388ecf79c010
-- title:
--   Cas Dom: cas K form
-- statement:
--   The Cas Dom construction uses the cas K form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L128-L137

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.SteepMult.CasDom.casK_form (k : ℕ) {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) (Ψ : (Fin k → NC R S) → W) :
    formT k B Ψ (GlobalTheory.BlockReps.casK (tAct k actW) Ψ) = ∑ a, ∑ b, (if sameBlock a b then
      formT k B (tAct k actW (Eab b a) Ψ) (tAct k actW (Eab b a) Ψ) else 0) := by sorry
