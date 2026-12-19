-- Prove2me | Theorems.hex_d5.hex_da.Thm_MultidimBFM_lemma_7_2
-- name    : MultidimBFM.lemma_7_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:55.561711+00:00
-- url     : https://prove2.me/theorems/d5da045a-2252-586c-809e-f29f6c3cbc7d
-- title:
--   Lemma 7.2 — g_prxos is the best player-respecting XOS minorant of g, within the integrality gap γ = O(log k)
-- statement:
--   Let $g:2^U\to\mathbb R_+$ be monotone subadditive (normalized) and $g_{prxos}(S):=\mathrm{LP}^*_{PFC}(S)$. Then
--   (a) $g_{prxos}$ is player-respecting XOS; hence $\sum_{i\in[k]}(g_{prxos}(S)-g_{prxos}(S-G_i))\le g_{prxos}(S)$ for all $S$;
--   (b) every player-respecting XOS $h\ge0$ with $h\le g$ satisfies $h\le g_{prxos}$;
--   (c) $g(S)/\gamma\le g_{prxos}(S)\le g(S)$ for all $S$, where $\gamma=\max_S$ (integrality gap of (PFC(S)));
--   (d) $\gamma\le O(\log k)$: there is $C>0$ with $\gamma\le C(1+\log k)$ for every instance with $k\ge1$ players and every monotone subadditive normalized $g\ge0$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - reading: g : 2^U → ℝ₊ subadditive → additionally g(∅) = 0; reason: the standing normalization of p. 10 ("we will always assume that v is normalized"); g plays the role of a valuation
--   - encoding: integrality gap of (PFC(S)) → integer optimum / LP optimum, 1 when the LP optimum is 0; reason: at LP optimum 0 the integer optimum is 0 too (a zero-value cover unions to S by subadditivity), so the ratio is 0/0; 1 is the neutral value
--   - encoding: γ ≤ O(log k) → ∃ C > 0 before every instance: γ ≤ C · (1 + log k); reason: O(·) with an absolute constant; 1 + log k avoids log 1 = 0 at k = 1
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 7.2, p. 34, PDF 35

import Mathlib
import Definitions.hex_d1.hex_6a.Def_MultidimBFM_PlayerRespecting

namespace MultidimBFM

open Finset

/-- **Lemma 7.2** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design,
arXiv:2508.09367v3, Lemma 7.2, p. 34, PDF 35). Let `g : 2^U → ℝ₊` be monotone subadditive and
`g_prxos(S) := LP*_PFC(S)`. Then (a) `g_prxos` is player-respecting XOS, hence
`Σ_i (g_prxos(S) − g_prxos(S − G_i)) ≤ g_prxos(S)`; (b) every player-respecting XOS `h ≤ g` has
`h ≤ g_prxos`; (c) `g(S)/γ ≤ g_prxos(S) ≤ g(S)` with `γ = max_S` (integrality gap of (PFC(S)));
(d) `γ ≤ O(log k)`.

**Formalization Note.** Parts (a)–(c) for the given instance; part (d) with a constant `Cst`
chosen before every instance and `1 + log k` in place of `log k` (`log 1 = 0`). `g(∅) = 0` is the
standing normalization; `h ≥ 0` because Definition 7.1's functions map to `ℝ₊`. -/
theorem lemma_7_2 {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ) (hg0 : g ∅ = 0)
    (hgnn : ∀ S, 0 ≤ g S) (hmono : IsMonotone g) (hsub : IsSubadditive g) :
    (IsPRXOS owner (gPrxos owner g) ∧
      ∀ S, ∑ i, (gPrxos owner g S - gPrxos owner g (S \ G owner i)) ≤ gPrxos owner g S) ∧
    (∀ h : Finset (Fin n) → ℝ, (∀ S, 0 ≤ h S) → IsPRXOS owner h → (∀ S, h S ≤ g S) →
      ∀ S, h S ≤ gPrxos owner g S) ∧
    (∀ S, g S / pfcGamma owner g ≤ gPrxos owner g S ∧ gPrxos owner g S ≤ g S) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ {n' k' : ℕ}, 0 < k' → ∀ (owner' : Fin n' → Fin k')
      (g' : Finset (Fin n') → ℝ), g' ∅ = 0 → (∀ S, 0 ≤ g' S) → IsMonotone g' →
      IsSubadditive g' → pfcGamma owner' g' ≤ Cst * (1 + Real.log k')) := by sorry

end MultidimBFM
