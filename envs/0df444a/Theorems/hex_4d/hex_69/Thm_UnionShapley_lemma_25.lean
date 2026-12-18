-- Prove2me | Theorems.hex_4d.hex_69.Thm_UnionShapley_lemma_25
-- name    : UnionShapley.lemma_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:44.137523+00:00
-- url     : https://prove2.me/theorems/4d69a191-c140-5a02-8388-31b39a8b5df5
-- title:
--   Lemma 25 — diagonal weight recurrence implies merge extension
-- statement:
--   A group weak consistent semivalue whose weights satisfy $p_t^q=p_{t+1}^{q+1}$ is a merge extension of a player value.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
--   - encoding: the merged player [S] of the game (N \ S ∪ {[S]}, v_[S]) → [S] is the fresh player mergedPlayer N = N.sup id + 1 ∉ N; mergeCarrier N S = insert [S] (N \ S); mergedGame N S v reads v(T \ {[S]} ∪ S) when [S] ∈ T; reason: the paper introduces [S] as a new player symbol; a fresh natural number realizes it inside the single player universe
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Lemma 25, p. 28 (PDF 28)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Lemma 25. -/
theorem lemma_25 (φ : GroupValue) (p : ℕ → ℕ → ℝ)
    (hp : AdmissibleWeights p) (hrep : RepresentsGroupWeights φ p)
    (hdiag : ∀ t q, 1 ≤ q → q ≤ t → p t q = p (t + 1) (q + 1)) :
    ∃ ψ : PlayerValue, IsMergeExtension φ ψ := by sorry

end UnionShapley
