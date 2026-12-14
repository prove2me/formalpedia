-- Prove2me | Theorems.hex_5c.hex_48.Thm_MindUpload_ReplicateGap_oneTrustedReadoutSeparatesTwoReplicateBands
-- name    : MindUpload.ReplicateGap.oneTrustedReadoutSeparatesTwoReplicateBands
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T14:37:57.155674+00:00
-- url     : https://prove2.me/theorems/5c4832cb-8212-5587-9167-fc0d4d3457f4
-- title:
--   When one trusted measurement resolves the two bands left by an unknown outlier
-- statement:
--   The observation-model and inverse-problem sections of Mind Uploading distinguish measured outputs from compatible underlying states. Consider a scalar calibration experiment with four sorted real readings a ≤ b ≤ c ≤ d. At least three readings are within e of the same latent value, but the identity of the possible arbitrary outlier is unknown. Show that the compatible latent values are exactly the union of the closed intervals [c−e,a+e] and [d−e,b+e].
--
--   Assume both intervals are nonempty. A trusted fifth readout is within f ≥ 0 of its latent value, with no outlier allowed. Prove that no fifth readout is compatible with a latent value from each of the two intervals if and only if 2f < d−a−2e. Equality does not suffice. In the formal statement the conditions x ≤ a+e and d−e ≤ y select the two sides among already compatible values. This toy model gives a precision target for an additional measurement; it assumes constant state and fixed deterministic error bounds, not calibrated biological noise or empirical guarantees.
-- source:
--   https://mind-upload.com/science.html

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.ReplicateGap

def Near (e x y : ℝ) : Prop := x-e ≤ y ∧ y ≤ x+e

def Fits (e a b c d x : ℝ) : Prop :=
  (Near e x a ∧ Near e x b ∧ Near e x c) ∨
  (Near e x a ∧ Near e x b ∧ Near e x d) ∨
  (Near e x a ∧ Near e x c ∧ Near e x d) ∨
  (Near e x b ∧ Near e x c ∧ Near e x d)

theorem oneTrustedReadoutSeparatesTwoReplicateBands
    (e f a b c d : ℝ) (hf : 0 ≤ f)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hL : c-e ≤ a+e) (hR : d-e ≤ b+e) :
    (∀ x : ℝ, Fits e a b c d x ↔
      (c-e ≤ x ∧ x ≤ a+e) ∨ (d-e ≤ x ∧ x ≤ b+e)) ∧
    ((∀ x y z : ℝ, Fits e a b c d x → Fits e a b c d y →
      x ≤ a+e → d-e ≤ y → Near f z x → Near f z y → False) ↔
      2*f < d-a-2*e) := by sorry

end MindUpload.ReplicateGap
