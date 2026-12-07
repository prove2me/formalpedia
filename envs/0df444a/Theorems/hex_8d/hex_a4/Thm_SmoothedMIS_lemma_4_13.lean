-- Prove2me | Theorems.hex_8d.hex_a4.Thm_SmoothedMIS_lemma_4_13
-- name    : SmoothedMIS.lemma_4_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-06T10:51:34.837464+00:00
-- url     : https://prove2.me/theorems/8da40b7e-fd15-4f06-9f84-9b3e548ed752
-- title:
--   Lemma 4.13 — Case (2b): $\mathcal A=\emptyset$ w.h.p.
-- statement:
--   Fix $c>0$, any constant $a\ge48(c+3)$, and put $\beta=2a$, so that $\lambda=2a\ln n$ and $k=\lceil a\ln n\rceil$ (the parameters of the analysis, §4.2). There is $n_0$, depending only on $c$ and $a$, such that for every $n\ge n_0$ and every base graph $G$ on $n$ vertices the following holds. If $M>0$, $z_H<n/\sqrt{B_0}$ and $z_Q<n/\sqrt t$, then $\mathcal A=\emptyset$ with probability at least $1-n^{-c-1}$.
--
--   The probability is over the random edges and the marks of Step 1. Case (2b): the helpers of Step 1 dominate every high vertex.
--
--   **Formalization Note** The base-graph quantities $M,z_H,t,z_Q$ are those of §4.2.1 and are compared as real numbers.
--
--   Differences from the source:
--   - reading: for all sufficiently large n → ∃ n0 depending only on c and a, before the base graph G; reason: the proof's thresholds involve only n, c and a (Theorem 4.1 needs this uniformity in G)
--   - encoding: a ≥ 48(c + 3) a constant and q ≥ 2c + 7 an integer (p.20) → every a ≥ 48(c + 3); q not in the statement; reason: q is used only inside the proof (Lemma 4.10), and the statement does not mention it
--   - encoding: the probabilities over the random edges R and the marks of Step 1 → the analysis law: smoothing coins on all pairs with probability min(1, β ln n/n) and independent mark coins κ_uv on all pairs with probability θ (clamped to [0,1]); reason: p.25 states that the per-pair coins have the same distribution as the algorithm; coins on edges of G change nothing; the clamps are the identity for large n
-- source:
--   Dey, Dufoulon, Moses Jr., Pandurangan, Smoothed Analysis for Distributed MIS (manuscript, STOC 2027 submission, sha256 dc2131db058466142db72a65b8482787f2b03f36c54eb18702fb92825cdfb42d), Lemma 4.13, p.28 (PDF p.30)

import Mathlib
import Definitions.hex_98.hex_b1.Def_SmoothedMIS_testSet

open MeasureTheory

namespace SmoothedMIS

/-- **Lemma 4.13 (Case (2b))** (Dey, Dufoulon, Moses Jr., Pandurangan, *Smoothed Analysis for Distributed
MIS* (manuscript, sha256 dc2131db…), Lemma 4.13, p.28). If `M > 0`, `z_H < n/√B0` and `z_Q < n/√t`,
then, for all sufficiently large `n`, `𝒜 = ∅` with probability at least `1 − n^{−c−1}`.

**Formalization Note** The parameters of the analysis (§4.2, p.20): `c > 0`, any constant
`a ≥ 48(c + 3)`, `β = 2a` (so `λ = 2a ln n`), `k = ⌈a ln n⌉`. The probability is over the
analysis law `anaLaw n β` (smoothing coins and the mark coins `κ` of p.25). `n0` depends on
`c` and `a` only, not on the base graph `G : SimpleGraph (Fin n)`. All base-graph quantities
(`M, z_H, t, z_Q`) are those of §4.2.1 and are compared as reals. -/
theorem lemma_4_13 : ∀ c : ℝ, 0 < c → ∀ a : ℝ, 48 * (c + 3) ≤ a → ∃ n0 : ℕ, ∀ n ≥ n0,
    ∀ G : SimpleGraph (Fin n), 0 < M G → (zH G : ℝ) < n / Real.sqrt (B0 n) →
      (zQ a G : ℝ) < n / Real.sqrt (tParam a G) →
      1 - (n : ℝ) ^ (-c - 1) ≤ (anaLaw n (2 * a) {ω | activeSet (2 * a) G ω = ∅}).toReal := by sorry

end SmoothedMIS
