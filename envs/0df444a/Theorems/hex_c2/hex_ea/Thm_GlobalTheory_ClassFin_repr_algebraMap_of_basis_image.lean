-- Prove2me | Theorems.hex_c2.hex_ea.Thm_GlobalTheory_ClassFin_repr_algebraMap_of_basis_image
-- name    : GlobalTheory.ClassFin.repr_algebraMap_of_basis_image
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:16:27.444896+00:00
-- url     : https://prove2.me/theorems/c2eac728-afcc-5bee-8d19-3b75c7f85b48
-- title:
--   Class Fin: repr algebra Map of basis image
-- statement:
--   The Class Fin construction uses the repr algebra Map of basis image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CoordsLeftMulMatrixConstBaseChange.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/CoordsLeftMulMatrixConstBaseChange.lean#L8-L22

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordsLeftMulMatrixConstBaseChange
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

theorem GlobalTheory.ClassFin.repr_algebraMap_of_basis_image (F β : Type) [Field F] [Algebra ℚ F] [Fintype β]
    (ω : Module.Basis β ℚ F) (R A : Type) [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra R A]
    [Algebra F A] (b : Module.Basis β R A) (hb : ∀ i, b i = algebraMap F A (ω i)) (x : F) (k : β) :
    b.repr (algebraMap F A x) k = algebraMap ℚ R (ω.repr x k) := by sorry
