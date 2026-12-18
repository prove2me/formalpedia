-- Prove2me | Theorems.hex_d1.hex_1f.Thm_LocalDecodersFT_lemma_3_9
-- name    : LocalDecodersFT.lemma_3_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:38.394374+00:00
-- url     : https://prove2.me/theorems/d11f9e1d-521a-54cf-9126-acd74bc5a841
-- title:
--   Lemma 3.9 — cluster erosion ⇒ cluster decoupling
-- statement:
--   Let $\mathcal A$ be a cellular-automaton decoder on $\mathbb Z_L^D$ satisfying linear cluster erosion. Then $\mathcal A$ satisfies cluster decoupling (Definition 3.8). That is, there is $\mu\ge1$ such that for every $r\ge1$, every site $x$ and every initial error configuration with no error in the annulus $B_{\mu r}(x)\setminus B_r(x)$,
--   $$\Delta\zeta=\Delta\zeta_{\mathrm{in}}+\Delta\zeta_{\mathrm{out}}.$$
--   Here $\zeta_{\mathrm{in}}$ and $\zeta_{\mathrm{out}}$ are the trajectories started from the errors in $B_r(x)$ and from the errors outside $B_{\mu r}(x)$.
--
--   Decoupling lets well-separated groups of errors be decoded independently, which is the basis of the hierarchical analysis.
--
--   Differences from the source:
--   - reading: "cellular-automaton decoder" (assumptions of Section 2.1) → IsCADecoder: the rule depends only on a neighbourhood containing the site, the clock increments, defect-gated flips and syndrome consistency along trajectories, message output and flips independent of correction channels, trivial messages stay trivial; reason: these are the Section 2.1 axioms; the site belonging to its own neighbourhood is what makes "trivial messages remain trivial" and the clock rule meaningful
--   - generalization: finite lattice Λ = ℤ_L^D → every L, including L = 0 (Λ = ℤ^D); reason: the L ≥ 1 cases are the paper's statement; L = 0 adds the infinite lattice
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 3.9, p. 24

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

namespace LocalDecodersFT

/-- Lemma 3.9 (arXiv:2609.11457v2, p. 24). If a CA decoder satisfies linear cluster erosion, then
it also satisfies cluster decoupling. -/
theorem lemma_3_9 {D ne nm q L : ℕ} (A : CARule D ne nm q) (hA : IsCADecoder A L)
    (hcl : A.IsLinearClusterErosion L) :
    A.IsClusterDecoupling L := by sorry

end LocalDecodersFT
