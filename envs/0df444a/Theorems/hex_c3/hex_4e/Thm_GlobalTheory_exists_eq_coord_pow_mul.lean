-- Prove2me | Theorems.hex_c3.hex_4e.Thm_GlobalTheory_exists_eq_coord_pow_mul
-- name    : GlobalTheory.exists_eq_coord_pow_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:18.703421+00:00
-- url     : https://prove2.me/theorems/c34e7a3b-9a15-546f-9fc3-1a02f0e9efdb
-- title:
--   Global Theory: exists eq coord pow mul
-- statement:
--   The Global Theory construction uses the exists eq coord pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L112-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NeZeroOnHyperplaneOfEventuallyNeZero.lean#L112-L141

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}

theorem GlobalTheory.exists_eq_coord_pow_mul {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (r j))) (i : ι) {a : ι → ℂ}
    (ha : a ∈ univ.pi fun j => ball (0 : ℂ) (r j))
    (h0 : ∀ t ∈ ball (0 : ℂ) (r i), t ≠ 0 → f (update a i t) ≠ 0) :
    ∃ (m : ℕ) (g : (ι → ℂ) → ℂ), DifferentiableOn ℂ g (univ.pi fun j => ball 0 (r j)) ∧
      (∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), f z = z i ^ m * g z) ∧
      ∃ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), g (update z i 0) ≠ 0 := by sorry
