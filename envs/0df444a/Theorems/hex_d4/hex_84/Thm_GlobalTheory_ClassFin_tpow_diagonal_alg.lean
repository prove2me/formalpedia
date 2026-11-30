-- Prove2me | Theorems.hex_d4.hex_84.Thm_GlobalTheory_ClassFin_tpow_diagonal_alg
-- name    : GlobalTheory.ClassFin.tpow_diagonal_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:15:03.034716+00:00
-- url     : https://prove2.me/theorems/d4842fbd-d3f9-4dc6-b6c0-6749d4cc1721
-- title:
--   Class Fin: tpow diagonal alg
-- statement:
--   The Class Fin construction uses the tpow diagonal alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MatrixKroneckerPowerTensorActionAlgebra.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MatrixKroneckerPowerTensorActionAlgebra.lean#L12-L21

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

theorem GlobalTheory.ClassFin.tpow_diagonal_alg (n : ℕ) (a : ι → R) :
    tpow n (diagonal a) = diagonal (fun b : Fin n → ι => ∏ j, a (b j)) := by sorry
