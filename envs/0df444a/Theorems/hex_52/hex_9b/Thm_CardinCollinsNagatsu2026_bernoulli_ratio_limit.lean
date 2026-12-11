-- Prove2me | Theorems.hex_52.hex_9b.Thm_CardinCollinsNagatsu2026_bernoulli_ratio_limit
-- name    : CardinCollinsNagatsu2026.bernoulli_ratio_limit
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:29:52.700398+00:00
-- url     : https://prove2.me/theorems/529b0098-8938-5a9b-bbe0-3a97dcc3e296
-- title:
--   The Bernoulli ratio limit e^{c^2/2}
-- statement:
--   For sequences with N tending to infinity, matchings E with exponents >= 2, and |E|/sqrt N tending to c > 0, the ratio g_N/h_N tends to e^{c^2/2}.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2, Theorem (Comparison with Bernoulli variables), last sentence

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem bernoulli_ratio_limit (Nn : ℕ → ℕ) (hN4 : ∀ n, 4 ≤ Nn n) (hNlim : Filter.Tendsto Nn Filter.atTop Filter.atTop)
    (E : ∀ n, Finset (Fin (Nn n) × Fin (Nn n))) (hE : ∀ n, IsMatching (E n))
    (ℓ : ∀ n, Fin (Nn n) × Fin (Nn n) → ℕ) (hℓ : ∀ n, ∀ e ∈ E n, 2 ≤ ℓ n e) (c : ℝ) (hc : 0 < c)
    (hm : Filter.Tendsto (fun n => ((E n).card : ℝ) / Real.sqrt (Nn n)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n => gMoment (Nn n) (E n) (ℓ n) / hMoment (Nn n) (E n) (ℓ n))
      Filter.atTop (nhds (Real.exp (c ^ 2 / 2))) := by sorry

end CardinCollinsNagatsu2026
