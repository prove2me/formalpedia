-- Prove2me | Theorems.hex_6e.hex_d2.Thm_GlobalTheory_RefForm_cT_diag_mul_diag
-- name    : GlobalTheory.RefForm.cT_diag_mul_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:07:18.630495+00:00
-- url     : https://prove2.me/theorems/6ed269e6-e1ca-5e65-8448-8f3de5dbbb39
-- title:
--   Ref Form: c T diag mul diag
-- statement:
--   The Ref Form construction uses the c T diag mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalHermitianForm.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalHermitianForm.lean#L22-L30

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_38.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLCharpolyEq
import Definitions.hex_7d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalHermitianForm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RefForm

theorem GlobalTheory.RefForm.cT_diag_mul_diag {k : ℕ} (μ : Fin k → ℂ) (hμ : ∀ r, ‖μ r‖ = 1) :
    cT (starRingEnd ℂ) (Matrix.diagonal μ) * Matrix.diagonal μ = 1 := by sorry
