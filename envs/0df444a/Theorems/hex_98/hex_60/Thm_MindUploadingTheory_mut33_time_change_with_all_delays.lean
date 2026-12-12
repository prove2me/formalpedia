-- Prove2me | Theorems.hex_98.hex_60.Thm_MindUploadingTheory_mut33_time_change_with_all_delays
-- name    : MindUploadingTheory.mut33_time_change_with_all_delays
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:55:16.17821+00:00
-- url     : https://prove2.me/theorems/9860e678-c47a-5705-87ff-bf9c2dbad0fe
-- title:
--   C18-L1: time rescaling transforms every delay and external signal
-- statement:
--   For a positive clock factor, changing from physical time t to internal time s=k t gives an equivalent path equation with unit internal speed, every delay multiplied by k, and the external input evaluated at s/k. The equivalence includes the reverse time transformation.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C18 and C18-L1/L2. The scalar delay stability boundary is Hayes' classical result, checked against J. Nishiguchi, Stability region and critical delay, arXiv:2109.10426v2, Theorem 2.1 and the spectral-stability discussion. https://arxiv.org/html/2109.10426v2

import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut33_time_change_with_all_delays {n : ℕ} {E Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (hk : 0 < k) (f : E → (Fin n → E) → Z → E)
    (τ : Fin n → ℝ) (hτ : ∀ i, 0 ≤ τ i) (u : ℝ → Z) (x : ℝ → E) :
    MUT_MultiDelayPath k f τ u x ↔
      MUT_MultiDelayPath 1 f (fun i => k*τ i)
        (fun s => u (s/k)) (fun s => x (s/k)) := by sorry

end MindUploadingTheory
