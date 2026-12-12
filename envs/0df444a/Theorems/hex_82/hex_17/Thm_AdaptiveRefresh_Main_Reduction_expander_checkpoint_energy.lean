-- Prove2me | Theorems.hex_82.hex_17.Thm_AdaptiveRefresh_Main_Reduction_expander_checkpoint_energy
-- name    : AdaptiveRefresh.Main.Reduction.expander_checkpoint_energy
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T02:08:03.545138+00:00
-- url     : https://prove2.me/theorems/8217eed2-fb53-53ae-a2d6-9b864fc67d28
-- title:
--   Additive to relative error on the active vertices of a graph
-- statement:
--   A Poincare inequality on active vertices converts an operator-norm error to relative spectral error. Every endpoint of a live edge is active.
-- source:
--   Auxiliary form of Property 3.1 in https://arxiv.org/pdf/2612.15095#page=6

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
set_option autoImplicit false
open AdaptiveRefresh.Main SpectralSparsify.Sampling
open scoped BigOperators

theorem AdaptiveRefresh.Main.Reduction.expander_checkpoint_energy {n : ℕ} {G H : Graph} {ε gap : ℝ}
    (hε : 0 ≤ ε) (hG : ValidGraph n G) (hH : ReweightedSubgraph n G H)
    (active : Fin n → Bool)
    (hActive : ∀ e ∈ G, ∃ (hu : e.u < n) (hv : e.v < n),
      active ⟨e.u, hu⟩ = true ∧ active ⟨e.v, hv⟩ = true)
    (hPoincare : ∀ x : Fin n → ℝ, ∃ a : ℝ,
      gap * (∑ v, (if active v then x v - a else 0) ^ 2) ≤ lapForm (pairWeights n G) x)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * gap) :
    SpectralApprox n ε G H := by sorry
