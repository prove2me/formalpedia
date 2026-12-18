-- Prove2me | Theorems.hex_70.hex_bc.Thm_UnionShapley_theorem_11
-- name    : UnionShapley.theorem_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:39.007807+00:00
-- url     : https://prove2.me/theorems/70bca1e7-dc92-5f9e-b176-9dbc2b36777d
-- title:
--   Theorem 11 (corrected: semivalue normalization C(n−1, t−1)) — unique sum, merge, and sequential extensions
-- statement:
--   Every consistent player semivalue has a unique sum extension, a unique merge extension, and a unique sequential extension, and each of the three extensions is a group weak consistent semivalue.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
--   - encoding: the merged player [S] of the game (N \ S ∪ {[S]}, v_[S]) → [S] is the fresh player mergedPlayer N = N.sup id + 1 ∉ N; mergeCarrier N S = insert [S] (N \ S); mergedGame N S v reads v(T \ {[S]} ∪ S) when [S] ∈ T; reason: the paper introduces [S] as a new player symbol; a fresh natural number realizes it inside the single player universe
--   - correction: semivalue normalization ∑_{i=1}^{n} C(n, i−1) β(i) = 1 (p. 5, eq. (1)) → ∑_{t=1}^{n} C(n−1, t−1) β(t) = 1 for every nonempty N; reason: typo: under the printed C(n, i−1) the Shapley value β(t)=(t−1)!(n−t)!/n! sums to the harmonic number H_n and the Banzhaf value β=1/2^{n−1} to (2^n−1)/2^{n−1}, contradicting the paper's statement that both are semivalues; the proof of Lemma 23 (p. 23) derives p_1 = 1 from the C(n−1, ·) normalization. N = ∅ has no players and no normalization
--   - reading: semivalue weights β : [|N|] → ℝ (eq. (1), p. 5) → β(t) ≥ 0 for 1 ≤ t ≤ |N|; reason: the paper identifies semivalues with Weber's characterization by Linearity, Symmetry, Dummy Player and Monotonicity (p. 5), which forces β ≥ 0, and the proof of Lemma 23 (p. 23) obtains nonnegative dividend weights from Monotonicity; with signed β, Lemma 23 fails (n = 2, β(1) = 2, β(2) = −1 gives p_2 = −1)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 11, p. 12 (PDF 12)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 11, all three unique extensions. -/
theorem theorem_11 (ψ : PlayerValue) (hψ : IsConsistentSemivalue ψ) :
    ExistsUniqueValue (fun φ => IsSumExtension φ ψ ∧ IsGroupWeakConsistentSemivalue φ) ∧
    ExistsUniqueValue (fun φ => IsMergeExtension φ ψ ∧ IsGroupWeakConsistentSemivalue φ) ∧
    ExistsUniqueValue (fun φ => IsSequentialExtension φ ψ ∧ IsGroupWeakConsistentSemivalue φ) := by sorry

end UnionShapley
