-- Prove2me | Theorems.hex_ce.hex_14.Thm_Superorthogonal_Auto_pointwise_estimate
-- name    : Superorthogonal.Auto.pointwise_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:59:58.903469+00:00
-- url     : https://prove2.me/theorems/ce1460ce-239a-5a7c-83dd-f7772bcfdc32
-- title:
--   Auto: pointwise estimate
-- statement:
--   The Auto construction uses the pointwise estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/PointwiseEstimate.lean#L1350-L1354
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/PointwiseEstimate.lean#L1350-L1354

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_09.hex_d8.Def_LeanSuperorthogonality_Auto_PointwiseEstimate
set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
open Superorthogonal
open MeasureTheory Nat Set
open GPRY
variable {α : Type*} [MeasurableSpace α]
variable (μ : Measure α)
variable {ι : Type*} [Countable ι]
attribute [local instance] Superorthogonal._p2m_local_instance_b52d4524cc_25
attribute [local instance] Superorthogonal._p2m_local_instance_b52d4524cc_26
variable {k : ℕ}
open Superorthogonal.Auto

theorem Superorthogonal.Auto.pointwise_estimate (hk : 2 ≤ k) (a : Fin k → ι → ℂ)
  (ha : ∀ i, Summable (fun j ↦ ‖a i j‖)) : ‖Q a - ∏ i, s (a i)‖ₑ ≤
      (((k)! - 1 : ENNReal) * (B hk a) ^ 2 * (max (A hk a) (B hk a)) ^ (k - 2)) := by sorry
