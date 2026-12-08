-- Prove2me | Theorems.hex_6e.hex_da.Thm_RazborovPerm_lemma_6
-- name    : RazborovPerm.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:46.433998+00:00
-- url     : https://prove2.me/theorems/6eda6c41-76cb-56de-9ac2-4b89cbf3fb99
-- title:
--   Lemma 6 — $\mathbf P[E_-\in\delta_-(M_1,M_2)]\le(1-2^{-s})^{\sqrt r/s}\sum_{i=0}^s i!\binom mi^2$ (corrected: $\binom mi$ for the printed $\binom ni$)
-- statement:
--   For every $m\ge256$ (so that $s\ge1$) and arbitrary $M_1,M_2\in\mathfrak M_m$, $\mathbf P[E_-\in\delta_-(M_1,M_2)]\le(1-2^{-s})^{\sqrt r/s}\cdot\sum_{i=0}^{s}i!\binom mi^2$, where $E_-=E(h)$ for a uniform $h$ and $\delta_-$ is formed with the join of $\mathfrak M_m$.
--
--   Differences from the source:
--   - correction: Σ_{i=0}^s i!·C(n, i)² with n = m² → Σ_{i=0}^s i!·C(m, i)²; reason: the proof bounds the number of terms by card 𝔘, and the matchings of i edges in K_{m,m} number C(m,i)²·i!; (32)–(33) on p. 492 use C(m,i). Since C(m,i) ≤ C(m²,i), the stated bound implies the printed one
--   - encoding: √r/s with s from (20) → hypothesis m ≥ 256; reason: m ≥ 256 is exactly s ≥ 1; it only excludes the undefined exponent √r/0
--   - encoding: (1 − 2^{−s})^{√r/s}; probabilities of E₋ → real power (1 − (1/2)^s)^(√r/s); counting ratio over h ∈ {0,1}^{V∪W}; reason: same values
-- source:
--   Razborov, Math. Notes 37 (1985), Lemma 6, p. 491

import Mathlib
import Definitions.hex_5f.hex_71.Def_RazborovPerm_RegularLattice
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent
import Definitions.hex_7e.hex_9c.Def_RazborovPerm_Random

set_option autoImplicit false

namespace RazborovPerm

/-- Lemma 6 (Razborov, Math. Notes 37 (1985), p. 491), with `C(m, i)` for the printed `C(n, i)`:
for `m ≥ 256` (so `s ≥ 1`) and arbitrary `M₁, M₂ ∈ 𝔐ₘ`,
`P[E₋ ∈ δ₋(M₁, M₂)] ≤ (1 − 2^{−s})^{√r/s} · Σ_{i=0}^{s} i! C(m, i)²`, with `δ₋` taken with the join
of `𝔐ₘ` and `E₋ = E(h)` for a uniform `h`. -/
theorem lemma_6 (m : ℕ) (hm : 256 ≤ m) (M₁ M₂ : Set (Finset (Fin m × Fin m)))
    (hM₁ : M₁ ∈ frakM m) (hM₂ : M₂ ∈ frakM m) :
    probMinus m (deltaMinus (frakM m) M₁ M₂) ≤
      (1 - (2 : ℝ)⁻¹ ^ sParam m) ^ (Real.sqrt (rParam m) / (sParam m : ℝ)) *
        ∑ i ∈ Finset.range (sParam m + 1), ((i.factorial * m.choose i ^ 2 : ℕ) : ℝ) := by sorry

end RazborovPerm
