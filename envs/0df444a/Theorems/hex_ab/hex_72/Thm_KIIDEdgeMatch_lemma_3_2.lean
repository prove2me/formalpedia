-- Prove2me | Theorems.hex_ab.hex_72.Thm_KIIDEdgeMatch_lemma_3_2
-- name    : KIIDEdgeMatch.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:27.899509+00:00
-- url     : https://prove2.me/theorems/ab723929-11bc-54ca-80b9-d830cc793b12
-- title:
--   Lemma 3.2 — phase-2 bound for Boosted Suggested Matching (corrected: exact factors (1 − 2/m)^{⌊ρm⌋}, (1 − 1/m)^{⌊ρm⌋})
-- statement:
--   **Lemma 3.2** (corrected). For Boosted Suggested Matching with a fixed $\rho\in[0,1]$ fed with a maximum matching $M^*$, let $r = \lfloor\rho m\rfloor$ be the number of phase-1 rounds. Then
--   $$\mathbb E[m_2] \ge \Big(1-\frac2m\Big)^{r}\,\mathbb E[\hat g(m-r)] + \Big(1-\frac1m\Big)^{r}\,\mathbb E[\bar g(m-r)],$$
--   where $\hat g, \bar g$ are those of the unconstrained Greedy run on $m-r$ KIID arrivals.
--
--   The printed factors $e^{-2\rho}$ and $e^{-\rho}$ are the $m\to\infty$ limits of these (footnote 5) and fail at finite $m$: for $c$ disjoint paths $a_i b_i c_i$ with $M^* = \{a_ib_i\}$ ($m = 2c$), $\hat g\equiv 0$ and $\mathbb E[m_2] = (1-1/m)^{r}\,\mathbb E[\bar g(m-r)] < e^{-\rho}\,\mathbb E[\bar g(m-r)]$ whenever $\rho m$ is a positive integer (e.g. $\rho = 1/2$, $m$ even).
--
--   Differences from the source:
--   - correction: E[m₂] ≥ e^{−2ρ}·E[ĝ((1 − ρ)m)] + e^{−ρ}·E[ḡ((1 − ρ)m)] → E[m₂] ≥ (1 − 2/m)^r·E[ĝ(m − r)] + (1 − 1/m)^r·E[ḡ(m − r)] with r = ⌊ρm⌋; reason: false whenever ρm is a positive integer: on c disjoint paths a_i–b_i–c_i with M* = {a_i b_i} (m = 2c) ĝ ≡ 0 and the bound is tight with factor (1 − 1/m)^r < e^{−ρ}; the proof computes q(e) = (1 − 1/m)^{ρm}, (1 − 2/m)^{ρm} and then writes '= e^{−ρ}', '= e^{−2ρ}' (limits, footnote 5)
--   - encoding: phase 1 = rounds k ≤ ρ·m, phase 2 has (1 − ρ)m rounds → r = ⌊ρm⌋ phase-1 rounds and m − r phase-2 rounds; reason: k ≤ ρm for an integer k is k ≤ ⌊ρm⌋; (1 − ρ)m is not an integer in general
--   - encoding: E[m₂] over the run of the algorithm → average over E^m of |M₂(ω)|, M₂ the set Greedy selects in rounds r + 1..m with the vertices of M₁ matched; reason: the algorithm is deterministic, so its run is a function of the arrival sequence
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.2, p. 12 (PDF 13); proof p. 24 (PDF 25)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 3.2** (arXiv:2606.16537v1, p. 12, PDF 13), with the exact finite-`m` factors of its proof
(p. 24, PDF 25): for Boosted Suggested Matching with a fixed `ρ ∈ [0, 1]` and any maximum matching
`M*`, let `r = ⌊ρ m⌋` be the number of phase-1 rounds. Then
`E[m₂] ≥ (1 − 2/m)^r · E[ĝ(m − r)] + (1 − 1/m)^r · E[ḡ(m − r)]`, where `ĝ, ḡ` are those of the
unconstrained Greedy on `m − r` KIID arrivals. The printed factors `e^{−2ρ}, e^{−ρ}` are the
`m → ∞` limits of these and are not valid at finite `m`. -/
theorem lemma_3_2 {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (hM : G.IsMaxMatching M) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (1 - 2 / (G.m : ℝ)) ^ G.phaseOneRounds ρ *
        G.expectList (G.m - G.phaseOneRounds ρ) (fun K => (G.gHat M K : ℝ)) +
      (1 - 1 / (G.m : ℝ)) ^ G.phaseOneRounds ρ *
        G.expectList (G.m - G.phaseOneRounds ρ) (fun K => (G.gBar M K : ℝ)) ≤
      G.expectList G.m (fun ω => ((G.bsmM2 M ρ ω).card : ℝ)) := by sorry

end KIIDEdgeMatch
