-- Prove2me | Theorems.hex_95.hex_bc.Thm_PvsNP_selected_local_values_are_exact_for_verified_transport
-- name    : PvsNP.selected_local_values_are_exact_for_verified_transport
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:11.890958+00:00
-- url     : https://prove2.me/theorems/95bcd7c1-424d-564d-914c-1639c182871e
-- title:
--   Transport certificates are sound on a selected local cone
-- statement:
--   Reconstruct each track by composing local actions along its fixed-velocity path. Verify that each selected candidate cell follows the true stencil when its parents are reconstructed. If the selection is closed under the true parents and its initial values are correct, all selected candidate cells agree with the actual evolution.
-- source:
--   Exact local verification of a trajectory reconstructed from moving symbol actions.

import Definitions.hex_d7.hex_33.Def_PvsNP_AffineTransportInterfaces

theorem PvsNP.selected_local_values_are_exact_for_verified_transport {Track Slot Symbol : Type} (velocity : Track → ℤ) (initial : Track → ℤ → Symbol)
    (action : Track → ℕ → ℤ → Symbol → Symbol)
    (actual : ℕ → Track → ℤ → Symbol) (limit : ℕ)
    (parents : ℕ → Track → ℤ → Slot → Track × ℤ)
    (rule : ℕ → Track → ℤ → (Slot → Symbol) → Symbol)
    (selected : ℕ → Track → ℤ → Prop)
    (initialAgreement : ∀ i p, selected 0 i p → actual 0 i p = initial i p)
    (trueStep : ∀ t i p, actual (t + 1) i p =
      rule t i p (fun slot => actual t (parents t i p slot).1 (parents t i p slot).2))
    (dependence : ∀ t < limit, ∀ i p, selected (t + 1) i p →
      ∀ slot, selected t (parents t i p slot).1 (parents t i p slot).2)
    (check : ∀ t < limit, ∀ i p, selected (t + 1) i p →
      action i t (p - velocity i)
        (PvsNP.AffineTransportCertificate.reconstructed velocity initial action t i (p - velocity i)) =
        rule t i p (fun slot => PvsNP.AffineTransportCertificate.reconstructed velocity
          initial action t (parents t i p slot).1 (parents t i p slot).2)) :
    ∀ t ≤ limit, ∀ i p, selected t i p →
      PvsNP.AffineTransportCertificate.reconstructed velocity initial action t i p = actual t i p := by sorry
