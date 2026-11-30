-- Prove2me | Theorems.hex_a7.hex_3a.Thm_GlobalTheory_ClassFin_tpow_one_alg
-- name    : GlobalTheory.ClassFin.tpow_one_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:15.53626+00:00
-- url     : https://prove2.me/theorems/a73a1033-7bc3-4866-a1d9-cce702512f73
-- title:
--   Class Fin: tpow one alg
-- statement:
--   The Class Fin construction uses the tpow one alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MatrixKroneckerPowerTensorActionAlgebra.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MatrixKroneckerPowerTensorActionAlgebra.lean#L24-L26

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]
omit [Fintype ι]

theorem GlobalTheory.ClassFin.tpow_one_alg (n : ℕ) : tpow n (1 : Matrix ι ι R) = 1 := by sorry
