-- Prove2me | Theorems.hex_7a.hex_4e.Thm_BipartiteQS_InfoGain_lemma_4_26
-- name    : BipartiteQS.InfoGain.lemma_4_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:16.071984+00:00
-- url     : https://prove2.me/theorems/7a4ec2c6-0c41-5ef7-8b7e-d80b942f3ed8
-- title:
--   Lemma 4.26 — |χ(Ẽ) − χ(E)| ≤ 4√ε log d + 2μ(2√ε) for a pure ensemble and a high-fidelity mixed ensemble (corrected: weighted fidelity; ε ≤ 1/4 or bound ≥ log d)
-- statement:
--   Let $E=\{p_i,\rho_i=|\psi_i\rangle\langle\psi_i|\}$ be an ensemble of pure states and $\tilde E=\{p_i,\sigma_i\}$ an ensemble of mixed states, both on $\mathbb C^d$. If $\sum_ip_i\langle\psi_i|\sigma_i|\psi_i\rangle\ge1-\epsilon$ and either $\epsilon\le\tfrac14$ or $\log d\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon)$, then
--   $$|\chi(\tilde E)-\chi(E)|\le4\sqrt\epsilon\log d+2\mu(2\sqrt\epsilon),\qquad\mu(x)=\min\{-x\log x,\tfrac1e\},$$
--   where $\chi(\{p_i,\rho_i\})=S(\sum_ip_i\rho_i)-\sum_ip_iS(\rho_i)$ and all logarithms are to base 2.
--
--   Differences from the source:
--   - correction: hypothesis Σ_i ⟨ψ_i|σ_i|ψ_i⟩ ≥ 1 − ε, without the weights p_i (Lemma 4.26, p. 150) → 1 − ε ≤ Σ_i p_i Tr(|ψ_i⟩⟨ψ_i| σ_i); reason: the proof's first line is ε ≥ Σ_i p_i(1 − Tr ρ_iσ_i), and Theorem 4.27 applies the lemma with the weighted sum Σ_i (1/(2d))⟨ψ_i|σ_i|ψ_i⟩; the unweighted reading is false: d = 2, p = (½, ½), ψ_0 = |0⟩, ψ_1 = |1⟩, σ_0 = σ_1 = |0⟩⟨0| gives Σ_i⟨ψ_i|σ_i|ψ_i⟩ = 1 ≥ 1 − 0, yet |χ(Ẽ) − χ(E)| = |0 − 1| = 1 > 0 = bound at ε = 0; excluded cases: none beyond the counterexamples to the unweighted form
--   - correction: ε unrestricted → hypothesis ε ≤ 1/4 ∨ log d ≤ 4√ε log d + 2μ(2√ε); reason: for ε > 1/4 the argument x = 2√ε of μ exceeds 1, μ(x) = −x log x < 0 and the bound equals 2x log(d/x); since |χ(Ẽ) − χ(E)| ≤ log d always, the claim holds whenever this bound is ≥ log d, and for 1/4 < ε ≤ 1 − 1/d the bound 2x log(d/x) (x = 2√ε ∈ (1, 2)) is at least log d (concave in x, checked at both ends); otherwise ε > 1 − 1/d and the claim fails: d = 1 (both χ vanish, bound 2μ(2√ε) < 0), and for d ≥ 2 the ensemble p_i = 1/d, ψ_i = |i⟩, σ_i = |0⟩⟨0| has weighted fidelity 1/d ≥ 1 − ε and |χ(Ẽ) − χ(E)| = log d (d = 2, ε = 1: 1 > 4 + 2μ(2) = 0); for ε ≤ 1/4 the printed proof holds with Fannes' inequality in the Audenaert form δ log(d − 1) + h(δ) ≤ 2δ log d + μ(2δ) for δ ≤ 1/4 (checked numerically by the drafter for d ≤ 300 and d = 10^3…10^11, grid 10^-4) together with concavity and monotonicity of the majorant (ε ≤ 1/16), and |χ(Ẽ) − χ(E)| ≤ log d ≤ 4√ε log d with μ(2√ε) ≥ 0 (1/16 < ε ≤ 1/4); excluded cases: exactly the failing ones, ε > 1/4 with 4√ε log d + 2μ(2√ε) < log d
--   - encoding: ensembles E = {p_i, |ψ_i⟩⟨ψ_i|}, Ẽ = {p_i, σ_i} on ℂ^d; logarithms to base 2 (p. xviii); μ(x) = min{−x log x, 1/e} as printed → finite index type ι with p_i ≥ 0, Σ p_i = 1; unit vectors ψ_i and density matrices σ_i on ℂ^H with d = |H|; published vnEntropy; Real.logb 2; fannesMu; reason: Lean convention; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 4.26, p. 150

import Mathlib
import Definitions.hex_6e.hex_57.Def_BipartiteQS_InfoGain_Basic

namespace BipartiteQS.InfoGain

open QAlgorithms

/-- Lemma 4.26, Christandl 2006, arXiv:quant-ph/0604183v1, p. 150 (corrected: weighted
fidelity hypothesis; `ε ≤ 1/4` or the bound at least `log d`): let `E = {p_i, |ψ_i⟩⟨ψ_i|}` be an ensemble of pure states and
`Ẽ = {p_i, σ_i}` an ensemble of mixed states, both on `ℂ^d` (`d = |H|`). If
`Σ_i p_i ⟨ψ_i|σ_i|ψ_i⟩ ≥ 1 − ε` with `ε ≤ 1/4` or `log d ≤ 4√ε log d + 2μ(2√ε)`, then
`|χ(Ẽ) − χ(E)| ≤ 4√ε log d + 2μ(2√ε)`, `μ(x) = min{−x log x, 1/e}`, logs to base 2. -/
theorem lemma_4_26 {ι H : Type*} [Fintype ι] [Fintype H] [DecidableEq H]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ψ : ι → EuclideanSpace ℂ H) (hψ : ∀ i, ‖ψ i‖ = 1)
    (σ : ι → Matrix H H ℂ) (hσ : ∀ i, IsDensityMatrix (σ i))
    (ε : ℝ) (hε : ε ≤ 1 / 4 ∨
      Real.logb 2 (Fintype.card H : ℝ) ≤
        4 * Real.sqrt ε * Real.logb 2 (Fintype.card H : ℝ) + 2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε))
    (hfid : 1 - ε ≤ ∑ i, p i * overlap (pureDensity (ψ i)) (σ i)) :
    |holevoChi p σ - holevoChi p (fun i => pureDensity (ψ i))| ≤
      4 * Real.sqrt ε * Real.logb 2 (Fintype.card H : ℝ) + 2 * BipartiteQS.SquashedCont.fannesMu (2 * Real.sqrt ε) := by sorry

end BipartiteQS.InfoGain
