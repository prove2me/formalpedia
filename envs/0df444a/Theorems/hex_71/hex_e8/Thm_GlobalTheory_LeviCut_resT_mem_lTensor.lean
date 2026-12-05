-- Prove2me | Theorems.hex_71.hex_e8.Thm_GlobalTheory_LeviCut_resT_mem_lTensor
-- name    : GlobalTheory.LeviCut.resT_mem_lTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:29:45.762423+00:00
-- url     : https://prove2.me/theorems/71e8f6c5-70d4-5291-855f-61a5da7ccf78
-- title:
--   Levi Cut: res T mem l Tensor
-- statement:
--   The Levi Cut construction uses the res T mem l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L136-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L136-L169

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem GlobalTheory.LeviCut.resT_mem_lTensor (hS : SubstMem) (p q : ℕ) (ν : Fin (p + q) → ℕ)
    (f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ) (hf : f ∈ dualWeyl ℤ (p + q) (p + q) ν) :
    resT ℤ p q f ∈ LinearMap.range (LinearMap.lTensor (MvPolynomial (Fin p × Fin p) ℤ)
      (dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j))).subtype) := by sorry
