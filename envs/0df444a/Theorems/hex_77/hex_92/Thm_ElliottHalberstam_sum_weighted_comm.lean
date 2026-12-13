-- Prove2me | Theorems.hex_77.hex_92.Thm_ElliottHalberstam_sum_weighted_comm
-- name    : ElliottHalberstam.sum_weighted_comm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:40:01.271007+00:00
-- url     : https://prove2.me/theorems/77922b11-5d6d-592f-8112-5e9dceafd6d8
-- title:
--   Interchanging a sum over t with a weighted double sum
-- statement:
--   For finite sets $S \subseteq \mathbb{N}$, $T'$, weights $w_q$, coefficients $c_t$, finite sets $s_q$ and reals $g(t, q, \chi)$,
--   $$\sum_{q \in S} w_q \sum_{\chi \in s_q}\sum_{t \in T'} c_t\, g(t,q,\chi) = \sum_{t \in T'} c_t \sum_{q \in S} w_q \sum_{\chi \in s_q} g(t,q,\chi).$$
--
--   _Role:_ a bookkeeping identity in the decoupled bilinear large sieve.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L260-L272

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.sum_weighted_comm {T : Type*} (S : Finset ℕ) (T' : Finset T) (w : ℕ → ℝ) (c : T → ℝ)
    {β : ℕ → Type*} (s : ∀ q, Finset (β q)) (g : T → ∀ q, β q → ℝ) :
    ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ =
      ∑ t ∈ T', c t * ∑ q ∈ S, w q * ∑ χ ∈ s q, g t q χ := by sorry
