-- Prove2me | Theorems.hex_62.hex_cb.Thm_GlobalTheory_ClassFin_peirce_block_decomposition
-- name    : GlobalTheory.ClassFin.peirce_block_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:43.751858+00:00
-- url     : https://prove2.me/theorems/62cb72f9-1a18-4fdd-b6c0-6777223a328a
-- title:
--   Class Fin: peirce block decomposition
-- statement:
--   The Class Fin construction uses the peirce block decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/BlockDiagPartOfRatIdempotentOneAndMulOfTriangula.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/BlockDiagPartOfRatIdempotentOneAndMulOfTriangula.lean#L8-L35

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BlockDiagPartOfRatIdempotentOneAndMulOfTriangula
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

theorem GlobalTheory.ClassFin.peirce_block_decomposition {A : Type*} [Ring A] (E F : A) (hE : E * E = E) (hF : F * F = F) (hEF : E * F = 0)
    (hFE : F * E = 0) (h1 : E + F = 1) :
    E * 1 * E + F * 1 * F = 1 ∧
    (∀ x y : A, F * x * E = 0 → F * y * E = 0 →
      E * (x * y) * E + F * (x * y) * F = (E * x * E + F * x * F) * (E * y * E + F * y * F) ∧
        F * (x * y) * E = 0) ∧
    (∀ x : A, F * x * E = 0 → x = (E * x * E + F * x * F) + E * x * F) ∧
    (∀ x : A, E * (E * x * E + F * x * F) * E + F * (E * x * E + F * x * F) * F = E * x * E + F * x * F) := by sorry
