-- Prove2me | Theorems.hex_6b.hex_27.Thm_GlobalTheory_LeviCut_flat_quot_dualWeyl
-- name    : GlobalTheory.LeviCut.flat_quot_dualWeyl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:37:37.562641+00:00
-- url     : https://prove2.me/theorems/6b27785d-86b6-573e-b0a7-69192eafe1f3
-- title:
--   Levi Cut: flat quot dual Weyl
-- statement:
--   The Levi Cut construction uses the flat quot dual Weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionLatticeTensorOfSubstitutionSt.lean#L28-L38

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

theorem GlobalTheory.LeviCut.flat_quot_dualWeyl (q : ℕ) (ν : Fin q → ℕ) :
    Module.Flat ℤ (MvPolynomial (Fin q × Fin q) ℤ ⧸ dualWeyl ℤ q q ν) := by sorry
