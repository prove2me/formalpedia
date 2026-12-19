-- Prove2me | Theorems.hex_97.hex_d7.Thm_MultidimBFM_lemma_4_11
-- name    : MultidimBFM.lemma_4_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:32.004578+00:00
-- url     : https://prove2.me/theorems/97d7c32f-2ddc-51cb-9f02-c43b30d3ddd0
-- title:
--   Lemma 4.11 — random partitioning with ℓ excluded players
-- statement:
--   Let $g:2^U\to\mathbb R_+$ be subadditive (normalized) and $\ell\ge0$ an integer, $g_{-\ell}(S)=\min_{|I|\le\ell}g(S-\bigcup_{i\in I}G_i)$. For every $S\subseteq U$, with $S_j=S\cap U_j$ for the uniformly random split,
--   $$\Pr\Big[g_{-\ell}(S_1),\ g_{-\ell}(S_2)\ \ge\ \tfrac14\,g_{-(4\ell+1)}(S)\Big]\ge\tfrac12.$$
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - reading: g : 2^U → ℝ₊ subadditive → additionally g(∅) = 0; reason: the standing normalization of p. 10 ("we will always assume that v is normalized"); g plays the role of a valuation
--   - encoding: probability over the random partition (each player independently in N₁ or N₂ with probability 1/2) → splitProb: the number of splits ω : Fin k → Bool with the property divided by 2^k; reason: the same uniform distribution
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 4.11, p. 20, PDF 21

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition

namespace MultidimBFM

/-- **Lemma 4.11** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism
Design, arXiv:2508.09367v3, Lemma 4.11, p. 20, PDF 21). Let `g : 2^U → ℝ₊` be subadditive and
`ℓ ≥ 0` an integer. For any `S ⊆ U`, with `S_j = S ∩ U_j`,
`Pr[g_{-ℓ}(S₁), g_{-ℓ}(S₂) ≥ g_{-(4ℓ+1)}(S)/4] ≥ 1/2`.

**Formalization Note.** `g_{-ℓ}` is `vMinus owner g ℓ` (minimum over `|I| ≤ ℓ`). The probability
is over the uniformly random split. `g(∅) = 0` is the standing normalization. -/
theorem lemma_4_11 {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g) (ℓ : ℕ)
    (S : Finset (Fin n)) :
    1 / 2 ≤ splitProb (fun ω =>
      vMinus owner g (4 * ℓ + 1) S / 4 ≤ vMinus owner g ℓ (S ∩ U1 owner ω) ∧
        vMinus owner g (4 * ℓ + 1) S / 4 ≤ vMinus owner g ℓ (S ∩ U2 owner ω)) := by sorry

end MultidimBFM
