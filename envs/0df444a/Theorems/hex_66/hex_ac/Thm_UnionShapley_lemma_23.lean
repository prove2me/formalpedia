-- Prove2me | Theorems.hex_66.hex_ac.Thm_UnionShapley_lemma_23
-- name    : UnionShapley.lemma_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:53.98263+00:00
-- url     : https://prove2.me/theorems/66ac5342-c641-532f-9c66-fc5c95c6c5a3
-- title:
--   Lemma 23 (corrected: semivalue normalization C(n−1, t−1)) — dividend representation of consistent player semivalues
-- statement:
--   Every consistent player semivalue has one infinite nonnegative dividend-weight family $(p_t)_{t\ge1}$ with $p_1=1$ and $\phi_i(N,v)=\sum_{T\ni i}p_{|T|}\Delta_v(T)$. Conversely, not every nonnegative family with $p_1=1$ defines a consistent player semivalue.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
--   - correction: semivalue normalization ∑_{i=1}^{n} C(n, i−1) β(i) = 1 (p. 5, eq. (1)) → ∑_{t=1}^{n} C(n−1, t−1) β(t) = 1 for every nonempty N; reason: typo: under the printed C(n, i−1) the Shapley value β(t)=(t−1)!(n−t)!/n! sums to the harmonic number H_n and the Banzhaf value β=1/2^{n−1} to (2^n−1)/2^{n−1}, contradicting the paper's statement that both are semivalues; the proof of Lemma 23 (p. 23) derives p_1 = 1 from the C(n−1, ·) normalization. N = ∅ has no players and no normalization
--   - reading: semivalue weights β : [|N|] → ℝ (eq. (1), p. 5) → β(t) ≥ 0 for 1 ≤ t ≤ |N|; reason: the paper identifies semivalues with Weber's characterization by Linearity, Symmetry, Dummy Player and Monotonicity (p. 5), which forces β ≥ 0, and the proof of Lemma 23 (p. 23) obtains nonnegative dividend weights from Monotonicity; with signed β, Lemma 23 fails (n = 2, β(1) = 2, β(2) = −1 gives p_2 = −1)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Lemma 23, p. 23 (PDF 23)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Lemma 23. -/
theorem lemma_23 (ψ : PlayerValue) (hψ : IsConsistentSemivalue ψ) :
    (∃ p : ℕ → ℝ, (∀ t, 1 ≤ t → 0 ≤ p t) ∧ p 1 = 1 ∧
      PlayerDividendRepresentation ψ p) ∧
    ¬ (∀ p : ℕ → ℝ, ((∀ t, 1 ≤ t → 0 ≤ p t) ∧ p 1 = 1) →
      ∃ ψ' : PlayerValue, IsConsistentSemivalue ψ' ∧
        PlayerDividendRepresentation ψ' p) := by sorry

end UnionShapley
