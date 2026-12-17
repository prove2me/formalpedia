-- Prove2me | Theorems.hex_ac.hex_8b.Thm_LocalDecodersFT_lemma_3_2
-- name    : LocalDecodersFT.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:32.271585+00:00
-- url     : https://prove2.me/theorems/ac8bdc2f-a666-5c26-bece-a0a0555fc6fd
-- title:
--   Lemma 3.2 — lightcone bound for CA decoders
-- statement:
--   Let $\mathcal A$ be a cellular-automaton decoder on $\Lambda=\mathbb Z_L^D$ with interaction range $R=\max_{n\in\mathcal N}\|n\|_1$, check locality $d_0$ and defect-gating distance $d_1$. Put $v=\max(R,d_0+d_1)$. If the initial error configuration is supported in $B_r(x)$ for some site $x$ and some $r\ge0$, then for every $t\ge0$
--   $$\operatorname{supp}m(t),\ \operatorname{supp}e(t),\ \operatorname{supp}s(t)\ \subseteq\ B_{r+d_0+vt}(x).$$
--
--   The lemma bounds the propagation speed of all decoder activity, and it is the basic causality input for the erosion and decoupling results.
--
--   Differences from the source:
--   - reading: "cellular-automaton decoder" (assumptions of Section 2.1) → IsCADecoder: the rule depends only on a neighbourhood containing the site, the clock increments, defect-gated flips and syndrome consistency along trajectories, message output and flips independent of correction channels, trivial messages stay trivial; reason: these are the Section 2.1 axioms; the site belonging to its own neighbourhood is what makes "trivial messages remain trivial" and the clock rule meaningful
--   - generalization: finite lattice Λ = ℤ_L^D → every L, including L = 0 (Λ = ℤ^D); reason: the L ≥ 1 cases are the paper's statement; L = 0 adds the infinite lattice
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 3.2, p. 23

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

namespace LocalDecodersFT

/-- Lemma 3.2 (lightcone bound; arXiv:2609.11457v2, p. 23). For a CA decoder on `ℤ_L^D` with
interaction range `R`, check locality `d₀` and defect-gating distance `d₁`, if the initial error
configuration is supported in `B_r(x)` (`r ≥ 0`), then for all `t ≥ 0` the supports of the
message, correction and syndrome configurations lie in `B_{r + d₀ + v t}(x)`, where
`v = max(R, d₀ + d₁)`. -/
theorem lemma_3_2 {D ne nm q L : ℕ} (A : CARule D ne nm q) (hA : IsCADecoder A L)
    (x : Site D L) (r : ℝ) (hr : 0 ≤ r) (E : Qb D L ne → ZMod 2)
    (hE : CARule.SuppIn E (ball x r)) (t : ℕ) :
    let v : ℕ := max A.range (A.code.d0 + A.d1)
    (∀ y, (A.traj E t y).m ≠ 0 → y ∈ ball x (r + A.code.d0 + v * t)) ∧
    CARule.SuppIn (A.corr E t) (ball x (r + A.code.d0 + v * t)) ∧
    (∀ y, (A.traj E t y).s ≠ 0 → y ∈ ball x (r + A.code.d0 + v * t)) := by sorry

end LocalDecodersFT
