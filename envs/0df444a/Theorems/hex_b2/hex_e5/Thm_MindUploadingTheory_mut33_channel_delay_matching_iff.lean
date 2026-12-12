-- Prove2me | Theorems.hex_b2.hex_e5.Thm_MindUploadingTheory_mut33_channel_delay_matching_iff
-- name    : MindUploadingTheory.mut33_channel_delay_matching_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:54:31.587537+00:00
-- url     : https://prove2.me/theorems/b2e5cdac-eccf-5d82-8942-6938efdc2457
-- title:
--   C18: exact channel synchronization for unrestricted histories
-- statement:
--   If each named delayed channel must give the same readout for every continuous scalar history, matching the internal reference delays is equivalent to scaling each physical delay by the reciprocal clock factor. This necessity applies to distinguishable channel readouts, not to an unused channel or a restricted class of constant histories.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C18 and C18-L1/L2. The scalar delay stability boundary is Hayes' classical result, checked against J. Nishiguchi, Stability region and critical delay, arXiv:2109.10426v2, Theorem 2.1 and the spectral-stability discussion. https://arxiv.org/html/2109.10426v2

import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut33_channel_delay_matching_iff {n : ℕ} (k : ℝ) (hk : 0 < k) (τ τref : Fin n → ℝ) :
    (∀ i : Fin n, ∀ h : ℝ → ℝ, Continuous h → h (-k*τ i) = h (-τref i)) ↔
      ∀ i : Fin n, τ i = τref i/k := by sorry

end MindUploadingTheory
