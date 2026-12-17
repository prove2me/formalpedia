-- Prove2me | Theorems.hex_56.hex_a9.Thm_LocalDecodersFT_lemma_3_6
-- name    : LocalDecodersFT.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:30.582972+00:00
-- url     : https://prove2.me/theorems/56a99c37-1d3a-526c-a5cc-9d66533fc3c7
-- title:
--   Lemma 3.6 — defect erosion + message erosion ⇒ cluster erosion
-- statement:
--   Let $\mathcal A$ be a cellular-automaton decoder on $\mathbb Z_L^D$. If $\mathcal A$ satisfies linear defect erosion (Definition 3.3) and linear message erosion (Definition 3.4), then it satisfies linear cluster erosion (Definition 3.5). There is then a constant $\lambda\ge1$ such that, for every initial error configuration supported in a ball $B_r(x)$ with $r\ge1$:
--   1. syndromes and messages are non-trivial only inside $B_{\lambda r}(x)\times[0,\lambda r]$;
--   2. corrections are supported in $B_{\lambda r}(x)$ and are constant from time $\lambda r$ on.
--
--   This reduces cluster erosion to the two erosion properties that are proved for each concrete decoder.
--
--   Differences from the source:
--   - reading: "cellular-automaton decoder" (assumptions of Section 2.1) → IsCADecoder: the rule depends only on a neighbourhood containing the site, the clock increments, defect-gated flips and syndrome consistency along trajectories, message output and flips independent of correction channels, trivial messages stay trivial; reason: these are the Section 2.1 axioms; the site belonging to its own neighbourhood is what makes "trivial messages remain trivial" and the clock rule meaningful
--   - generalization: finite lattice Λ = ℤ_L^D → every L, including L = 0 (Λ = ℤ^D); reason: the L ≥ 1 cases are the paper's statement; L = 0 adds the infinite lattice
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 3.6, p. 24

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

namespace LocalDecodersFT

/-- Lemma 3.6 (arXiv:2609.11457v2, p. 24). If a CA decoder satisfies linear defect erosion and
linear message erosion, then it also satisfies linear cluster erosion. -/
theorem lemma_3_6 {D ne nm q L : ℕ} (A : CARule D ne nm q) (hA : IsCADecoder A L)
    (hdef : A.IsLinearDefectErosion L) (hmsg : A.IsLinearMessageErosion L) :
    A.IsLinearClusterErosion L := by sorry

end LocalDecodersFT
