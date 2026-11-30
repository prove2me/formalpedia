-- Prove2me | Theorems.hex_81.hex_6e.Thm_GlobalTheory_ClassFin_evC_aeval_invariants
-- name    : GlobalTheory.ClassFin.evC_aeval_invariants
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:16:00.11149+00:00
-- url     : https://prove2.me/theorems/816e7ee4-f756-4e56-9af7-012899a0be49
-- title:
--   Class Fin: ev C aeval invariants
-- statement:
--   The Class Fin construction uses the ev C aeval invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedImageSLUnderGeneratingInvariants.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedImageSLUnderGeneratingInvariants.lean#L13-L18

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedImageSLUnderGeneratingInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
open MvPolynomial
variable {ι : Type}

theorem GlobalTheory.ClassFin.evC_aeval_invariants {κ : Type} (Φ : κ → MvPolynomial (ι × ι) ℂ) (P : MvPolynomial κ ℂ)
    (y : Matrix ι ι ℂ) : evC (aeval Φ P) y = eval (fun k => evC (Φ k) y) P := by sorry
