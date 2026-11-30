-- Prove2me | Theorems.hex_91.hex_88.Thm_GlobalTheory_ClassFin_mem_pts_zeroSet_of_isReduced
-- name    : GlobalTheory.ClassFin.mem_pts_zeroSet_of_isReduced
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:21:48.990147+00:00
-- url     : https://prove2.me/theorems/91888f75-41a0-539d-b8f3-0d1e82c5ec5f
-- title:
--   Class Fin: mem pts zero Set of is Reduced
-- statement:
--   The Class Fin construction uses the mem pts zero Set of is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRatZariskiClosurePointsIffOfIsReduced.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemRatZariskiClosurePointsIffOfIsReduced.lean#L9-L28

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_94.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRatZariskiClosurePointsIffOfIsReduced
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

theorem GlobalTheory.ClassFin.mem_pts_zeroSet_of_isReduced :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S' : Set (MvPolynomial (ι × ι) ℚ)) (R : Type) [CommRing R]
      [Algebra ℚ R] (y : Matrix ι ι R),
      (y ∈ pts {g : Matrix ι ι ℂ | ∀ f ∈ S', ev f g = 0} R → ∀ f ∈ S', ev f y = 0) ∧
      (IsReduced R → (∀ f ∈ S', ev f y = 0) → y ∈ pts {g : Matrix ι ι ℂ | ∀ f ∈ S', ev f g = 0} R) := by sorry
