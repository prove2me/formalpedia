-- Prove2me | Theorems.hex_af.hex_22.Thm_RazborovPerm_lemma_3
-- name    : RazborovPerm.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:50.533901+00:00
-- url     : https://prove2.me/theorems/af22dec0-866a-5b8d-9a73-a89c722c6a73
-- title:
--   Lemma 3 — $\mathbf P[E_+\in\delta_+(M_1,M_2)]\le(s!\,r^s)^2(m-s-1)!/m!$
-- statement:
--   For every $m\ge1$ and arbitrary $M_1,M_2\in\mathfrak M_m$, $\mathbf P[E_+\in\delta_+(M_1,M_2)]\le(s!\,r^s)^2\cdot\frac{(m-s-1)!}{m!}$, where $E_+$ is a uniformly random perfect matching and $\delta_+$ is formed with the meet of $\mathfrak M_m$.
--
--   Differences from the source:
--   - encoding: E₊ uniform on Par* → the graph {(i, σ(i))} of a uniform permutation σ ∈ S_m; probability as a counting ratio over S_m; reason: σ ↦ its graph is a bijection S_m → Par*, so the laws agree
--   - encoding: m the size of an m × m matrix → m ≥ 1; reason: log₂ m in (20)–(21) is defined for m ≥ 1; then s < m, so m − s − 1 involves no truncated subtraction
-- source:
--   Razborov, Math. Notes 37 (1985), Lemma 3, p. 490

import Mathlib
import Definitions.hex_5f.hex_71.Def_RazborovPerm_RegularLattice
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent
import Definitions.hex_7e.hex_9c.Def_RazborovPerm_Random

set_option autoImplicit false

namespace RazborovPerm

/-- Lemma 3 (Razborov, Math. Notes 37 (1985), p. 490): for arbitrary `M₁, M₂ ∈ 𝔐ₘ`,
`P[E₊ ∈ δ₊(M₁, M₂)] ≤ (s! r^s)² · (m − s − 1)!/m!`, with `δ₊` taken with the meet of `𝔐ₘ` and
`E₊` a uniformly random perfect matching. -/
theorem lemma_3 (m : ℕ) (hm : 1 ≤ m) (M₁ M₂ : Set (Finset (Fin m × Fin m)))
    (hM₁ : M₁ ∈ frakM m) (hM₂ : M₂ ∈ frakM m) :
    probPlus m (deltaPlus (frakM m) M₁ M₂) ≤
      (((sParam m).factorial * rParam m ^ sParam m : ℕ) : ℝ) ^ 2 *
        ((m - sParam m - 1).factorial : ℝ) / (m.factorial : ℝ) := by sorry

end RazborovPerm
