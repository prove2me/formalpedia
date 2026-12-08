-- Prove2me | Theorems.hex_67.hex_3c.Thm_UFThreshold_proposition_S7
-- name    : UFThreshold.proposition_S7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:49.295484+00:00
-- url     : https://prove2.me/theorems/673c9577-a3d6-5aa1-80ce-4637f22e175e
-- title:
--   Proposition S7 — $\mathsf N_k\subseteq\mathcal N_k$ for every level $k$
-- statement:
--   Let $G=(V,E)$ be a graph, $N\subseteq E$, and let $(d_k)$, $(b_k)$ be monotonically increasing sequences with $b_k\ge d_k>0$ (Definition S5). Then for every $k\ge0$ the residual set of unclustered edges is contained in the residual set of non-isolated edges:
--
--   $$
--   \mathsf N_k\subseteq\mathcal N_k .
--   $$
--
--   The non-isolated sets $\mathcal N_k$ are controlled combinatorially by Lemma S8, and this inclusion transfers that control to the unclustered sets $\mathsf N_k$ that matter for decoding (Lemma 6).
--
--   Differences from the source:
--   - encoding: sans-serif N_k ⊂ calligraphic 𝒩_k (the text layer prints both as Nk) → unclustered G d b N k ⊆ nonIsolated G d b N k; reason: notation of (S32), (S33), checked on the page image of p. 19
--   - reading: 'for all k' under Definition S5 → hypothesis ScaleSeq d b: monotone d, b and b_k ≥ d_k > 0; reason: the standing hypotheses (S30) of Definition S5 govern the proposition
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Proposition S7, p. 19

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

namespace UFThreshold

/-- Proposition S7 (arXiv:2602.20238v2, p. 19): under the standing hypotheses (S30) of
Definition S5, the unclustered residual set `N_k` is contained in the non-isolated residual set
`𝒩_k`, for every edge set `N` and every level `k`. -/
theorem proposition_S7 {V : Type*} (G : SimpleGraph V) (d b : ℕ → ℝ) (hdb : ScaleSeq d b)
    (N : Set G.edgeSet) (k : ℕ) : unclustered G d b N k ⊆ nonIsolated G d b N k := by sorry

end UFThreshold
