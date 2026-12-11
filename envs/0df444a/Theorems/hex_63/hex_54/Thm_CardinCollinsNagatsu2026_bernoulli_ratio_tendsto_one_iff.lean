-- Prove2me | Theorems.hex_63.hex_54.Thm_CardinCollinsNagatsu2026_bernoulli_ratio_tendsto_one_iff
-- name    : CardinCollinsNagatsu2026.bernoulli_ratio_tendsto_one_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:30:03.553619+00:00
-- url     : https://prove2.me/theorems/635475d1-5650-5ad3-a7c2-96f1246cb05a
-- title:
--   The Bernoulli ratio tends to 1 iff m = o(sqrt N)
-- statement:
--   For sequences with N tending to infinity, matchings E with exponents >= 2, the ratio g_N/h_N tends to 1 if and only if |E|/sqrt N tends to 0.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2, Theorem (Comparison with Bernoulli variables)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem bernoulli_ratio_tendsto_one_iff (Nn : ℕ → ℕ) (hN4 : ∀ n, 4 ≤ Nn n) (hNlim : Filter.Tendsto Nn Filter.atTop Filter.atTop)
    (E : ∀ n, Finset (Fin (Nn n) × Fin (Nn n))) (hE : ∀ n, IsMatching (E n))
    (ℓ : ∀ n, Fin (Nn n) × Fin (Nn n) → ℕ) (hℓ : ∀ n, ∀ e ∈ E n, 2 ≤ ℓ n e) :
    Filter.Tendsto (fun n => gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n))
        Filter.atTop (nhds 1) ↔
      Filter.Tendsto (fun n => ((E n).card : ℝ) / Real.sqrt (Nn n)) Filter.atTop (nhds 0) := by sorry

end CardinCollinsNagatsu2026
