-- Prove2me | Theorems.hex_61.hex_d2.Thm_GlobalTheory_ClassFin_act_conjTranspose_of_isMinVec
-- name    : GlobalTheory.ClassFin.act_conjTranspose_of_isMinVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:06:06.456198+00:00
-- url     : https://prove2.me/theorems/61d248bc-c35f-5235-8b75-fba4254d4572
-- title:
--   Class Fin: act conj Transpose of is Min Vec
-- statement:
--   The Class Fin construction uses the act conj Transpose of is Min Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MinNormTensorStabilizerConjTransposeInvariant.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MinNormTensorStabilizerConjTransposeInvariant.lean#L91-L100

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorActionHermitianExpFixedOfMinNorm
import Definitions.hex_ad.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebraStatement
import Definitions.hex_72.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MinNormTensorStabilizerConjTransposeInvariant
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
open Matrix
open scoped Kronecker ComplexOrder TensorProduct MatrixOrder

theorem GlobalTheory.ClassFin.act_conjTranspose_of_isMinVec : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ)
    (v : _root_.GlobalTheory.ClassFin.TIdx ι d → ℂ), _root_.GlobalTheory.ClassFin.IsMinVec d v → ∀ g : Matrix ι ι ℂ, g.det = 1 →
      _root_.GlobalTheory.ClassFin.act d v g = v → _root_.GlobalTheory.ClassFin.act d v gᴴ = v := by sorry
