-- Prove2me | Theorems.hex_aa.hex_a2.Thm_GlobalTheory_ClassFin_exists_real_translate_isMinVec
-- name    : GlobalTheory.ClassFin.exists_real_translate_isMinVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:34.266549+00:00
-- url     : https://prove2.me/theorems/aaa28439-58e7-4a0d-82ef-e85529241b38
-- title:
--   Class Fin: exists real translate is Min Vec
-- statement:
--   The Class Fin construction uses the exists real translate is Min Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRealTranslateIsMinNormTensorInOrbit.lean#L149-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRealTranslateIsMinNormTensorInOrbit.lean#L149-L319

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorActionHermitianExpFixedOfMinNorm
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorPowerSumRightActionNormAndContinuity
import Definitions.hex_d5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealTranslateIsMinNormTensorInOrbit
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

theorem GlobalTheory.ClassFin.exists_real_translate_isMinVec : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (t : _root_.GlobalTheory.ClassFin.TIdx ι d → ℝ), (∃ w ∈ _root_.GlobalTheory.ClassFin.orb d (fun k => (t k : ℂ)), _root_.GlobalTheory.ClassFin.IsMinVec d w) → ∃ g : Matrix ι ι ℝ, g.det = 1 ∧ _root_.GlobalTheory.ClassFin.IsMinVec d (_root_.GlobalTheory.ClassFin.act d (fun k => (t k : ℂ)) (g.map (fun r : ℝ => (r : ℂ)))) := by sorry
