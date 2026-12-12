-- Prove2me | Theorems.hex_d8.hex_73.Thm_IsingPottsLadderV4_microscopic_tail_sum_eq_transferPow
-- name    : IsingPottsLadderV4.microscopic_tail_sum_eq_transferPow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:10.530327+00:00
-- url     : https://prove2.me/theorems/d8733d81-a26e-5e41-b429-02efe38c44e6
-- title:
--   Microscopic tail sum eq transfer Pow: Core non-circular bridge lemma: for EVERY finite state list `states`, EVERY bond kernel `K`,
-- statement:
--   Core non-circular bridge lemma: for EVERY finite state list `states`, EVERY bond kernel `K`,
--       EVERY start spin `s0`, and EVERY endpoint observable `g`, the explicit sum over all `|states|^n`
--       edge-weight products `∑_{τ} g(finalSpin s0 τ) * edgeWeightProd K s0 τ` equals `(T_K^n g)(s0)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.microscopic_tail_sum_eq_transferPow` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L170-L204

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.microscopic_tail_sum_eq_transferPow {α : Type} (states : List α) (K : α → α → Int)
    (g : α → Int) (n : Nat) (s0 : α) :
    listSum (fun tail => g (finalSpin s0 tail) * edgeWeightProd K s0 tail) (allHistories states n) =
    transferPow states K g n s0 := by sorry
