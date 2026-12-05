-- Prove2me | Theorems.hex_50.hex_22.Thm_GlobalTheory_SteepMult_CasDom_position_section
-- name    : GlobalTheory.SteepMult.CasDom.position_section
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:20:06.27147+00:00
-- url     : https://prove2.me/theorems/50228ace-d3c5-5f96-b898-95f1e2d69013
-- title:
--   Cas Dom: position section
-- statement:
--   The Cas Dom construction uses the position section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L14-L30

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem GlobalTheory.SteepMult.CasDom.position_section (k : ℕ) (i : Fin k) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (Z : Mat R S) (L : Module.End ℂ W)
    (Ψ : (Fin k → NC R S) → W) :
    ∑ g, formT 1 B (factorOp 1 0 Z (section1 Ψ i g)) (fun h => L (section1 Ψ i g h)) =
      (Fintype.card (NC R S) : ℂ) * formT k B (factorOp k i Z Ψ) (fun g => L (Ψ g)) := by sorry
