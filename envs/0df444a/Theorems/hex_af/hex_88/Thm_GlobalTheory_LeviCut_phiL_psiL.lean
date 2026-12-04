-- Prove2me | Theorems.hex_af.hex_88.Thm_GlobalTheory_LeviCut_phiL_psiL
-- name    : GlobalTheory.LeviCut.phiL_psiL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:30:02.766605+00:00
-- url     : https://prove2.me/theorems/af88a5a9-ec83-5a1e-ba6d-803bdea85054
-- title:
--   Levi Cut: phi L psi L
-- statement:
--   The Levi Cut construction uses the phi L psi L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L87-L96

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

theorem GlobalTheory.LeviCut.phiL_psiL (p q : ℕ) (f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ) :
    phiL p q (aeval (psiL p q) (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ) f)) = resT ℤ p q f := by sorry
