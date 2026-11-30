-- Prove2me | Theorems.hex_63.hex_aa.Thm_GlobalTheory_ClassFin_exists_poly_blk
-- name    : GlobalTheory.ClassFin.exists_poly_blk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:48:10.846296+00:00
-- url     : https://prove2.me/theorems/63aa88ef-78fb-5ad8-ad32-0e5575229879
-- title:
--   Class Fin: exists poly blk
-- statement:
--   The Class Fin construction uses the exists poly blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/DescendBlockDiagPartRatPolyOfFibreConst.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/DescendBlockDiagPartRatPolyOfFibreConst.lean#L31-L48

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatComponentMemRatPolysVanishingOnMatrixSetStatement
import Definitions.hex_59.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsComplexPolyBlockDiagPartOfFibreConstStatement
import Definitions.hex_f2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DescendBlockDiagPartRatPolyOfFibreConst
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

theorem GlobalTheory.ClassFin.exists_poly_blk {ι : Type} [Fintype ι] [DecidableEq ι] (e : Matrix ι ι ℚ) :
    ∃ s : ι × ι → MvPolynomial (ι × ι) ℚ, ∀ (x : Matrix ι ι ℂ) (ij : ι × ι),
      ev (s ij) x = blk e x ij.1 ij.2 := by sorry
