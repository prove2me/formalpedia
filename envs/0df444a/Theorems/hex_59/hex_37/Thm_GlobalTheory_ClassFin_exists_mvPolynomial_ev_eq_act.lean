-- Prove2me | Theorems.hex_59.hex_37.Thm_GlobalTheory_ClassFin_exists_mvPolynomial_ev_eq_act
-- name    : GlobalTheory.ClassFin.exists_mvPolynomial_ev_eq_act
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:21:37.369116+00:00
-- url     : https://prove2.me/theorems/59377c6e-e4bb-589d-b0b1-5af6b5359567
-- title:
--   Class Fin: exists mv Polynomial ev eq act
-- statement:
--   The Class Fin construction uses the exists mv Polynomial ev eq act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatPolyEvalEqTensorPowerSumRightAction.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRatPolyEvalEqTensorPowerSumRightAction.lean#L9-L15

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_5f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatPolyEvalEqTensorPowerSumRightAction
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

theorem GlobalTheory.ClassFin.exists_mvPolynomial_ev_eq_act : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℚ), ∃ Φ : TIdx ι d → MvPolynomial (ι × ι) ℚ, ∀ (R : Type) [CommRing R] [Algebra ℚ R] (y : Matrix ι ι R) (k : TIdx ι d), ev (Φ k) y = act d (fun k => algebraMap ℚ R (t k)) y k := by sorry
