-- Prove2me | Theorems.hex_b9.hex_e9.Thm_MultiunitProphetEVT_lemma_C_5
-- name    : MultiunitProphetEVT.lemma_C_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:49:23.451559+00:00
-- url     : https://prove2.me/theorems/b9e9fe10-56ae-5c74-9db4-bfb59073ea78
-- title:
--   Lemma C.5 — $\sum_{r=1}^k\Gamma(r-\gamma)/\Gamma(r)=\Gamma(k+1-\gamma)/((1-\gamma)\Gamma(k))$
-- statement:
--   Let $k\ge1$ and let $\gamma\in\mathbb R$ be such that $\Gamma(r-\gamma)$ is finite for $r=1,\dots,k$ (i.e. no $r-\gamma$ is a pole $0,-1,-2,\dots$; e.g. $\gamma<1$). Then
--   $$\sum_{r=1}^k\frac{\Gamma(r-\gamma)}{\Gamma(r)}=\frac{\Gamma(k+1-\gamma)}{(1-\gamma)\Gamma(k)}.$$
--
--   Differences from the source:
--   - encoding: Γ(r − γ) is finite for r = 1, …, k → r − γ ≠ −m for every m ∈ ℕ and r = 1, …, k; reason: Mathlib's Real.Gamma is 0 (not ∞) at the poles, so finiteness is written as 'not a pole'; same instances
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma C.5, p. A25 (PDF 44)

import Mathlib

namespace MultiunitProphetEVT

/-- **Lemma C.5** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Lemma C.5, p. A25 (PDF 44)). Let `k ∈ ℕ`, `k ≥ 1`, and let
`γ ∈ ℝ` be such that `Γ(r − γ)` is finite for all `r = 1, …, k`. Then
`∑_{r=1}^k Γ(r − γ)/Γ(r) = Γ(k + 1 − γ)/((1 − γ) Γ(k))`.

**Formalization Note.** "`Γ(r − γ)` is finite" means `r − γ` is not a pole of `Γ`, i.e. not one of
`0, −1, −2, …` (Mathlib's `Real.Gamma` takes the junk value `0` at the poles, so this is written
as a hypothesis, not as finiteness). -/
theorem lemma_C_5 (k : ℕ) (hk : 1 ≤ k) (γ : ℝ)
    (hγ : ∀ r ∈ Finset.Icc 1 k, ∀ m : ℕ, (r : ℝ) - γ ≠ -(m : ℝ)) :
    ∑ r ∈ Finset.Icc 1 k, Real.Gamma ((r : ℝ) - γ) / Real.Gamma r =
      Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) := by sorry

end MultiunitProphetEVT
