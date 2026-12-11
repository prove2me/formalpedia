-- Prove2me | Theorems.hex_a7.hex_58.Thm_JezernikReineke2026_lemma_E
-- name    : JezernikReineke2026.lemma_E
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:56:01.39316+00:00
-- url     : https://prove2.me/theorems/a75819b8-9ccf-59c8-9baa-7d33ff10dddd
-- title:
--   Lemma 3.2: splitting the Euler form
-- statement:
--   For 0 <= r <= d <= n/2: E(d, d + r) = -(eps d - r)(epsHat d - r) - (n - 2d)((k - 1) d - r), and both terms on the right are increasing in r (for k >= 2).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.1, Lemma 3.2

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem lemma_E (k : ℕ) (hk : 2 ≤ k) (n d r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ d) (hdn : 2 * d ≤ n) :
    Eform k n d (d + r) =
        -(epsOpt k * d - r) * (epsHat k * d - r) - (n - 2 * d) * (((k : ℝ) - 1) * d - r) ∧
      ∀ r' : ℝ, r ≤ r' → r' ≤ d →
        -(epsOpt k * d - r) * (epsHat k * d - r) ≤ -(epsOpt k * d - r') * (epsHat k * d - r') ∧
        -(n - 2 * d) * (((k : ℝ) - 1) * d - r) ≤ -(n - 2 * d) * (((k : ℝ) - 1) * d - r') := by
  sorry

end JezernikReineke2026
