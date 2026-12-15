-- Prove2me | Theorems.hex_c8.hex_e3.Thm_SpecBeyondKW_proposition_6_2
-- name    : SpecBeyondKW.proposition_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:03.687125+00:00
-- url     : https://prove2.me/theorems/c8e33d5f-29ef-5b98-b20d-55ac3c6bc9b1
-- title:
--   Proposition 6.2 — trace-distance PCA with Mix(A_GPS)
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state with eigenvalues $\alpha_1\ge\dots\ge\alpha_d$ and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. Then with probability at least $0.99$,
--   $$D_{tr}(\rho,\hat\rho_{\le k})\le\tfrac12(\alpha_{k+1}+\dots+\alpha_d)+O(\sqrt{kd/n})+O(kd/n).$$
--   Thus, with $n=O(kd/\varepsilon^2)$ copies, $\hat\rho_{\le k}$ is a rank-$k$ approximation to $\rho$ with trace distance PCA error $\varepsilon$ (Definition 6.1), with high constant probability.
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: "with probability at least 0.99, for all …" (one event) → the measure of the set of outcomes satisfying the conjunction for all … is ≥ ENNReal.ofReal 0.99; reason: Lean convention; the measure is applied to a set (outer measure if it is not measurable)
--   - reading: ρ̂_{≤k} / the projector onto the top k eigenvectors, "ties settled arbitrarily" (p. 15) → the claim holds for every ordered orthonormal eigenbasis v (inside the probability event); reason: the proofs hold for every tie-breaking
--   - encoding: α_{k+1} + ⋯ + α_d (sorted eigenvalues of ρ) → Σ_{i ≥ k} spec ρ i (0-indexed); reason: spec is the sorted spectrum, index i is the paper’s i + 1
--   - encoding: O(√(kd/n)) + O(kd/n); "n = O(kd/ε²)" → ∃ K > 0 absolute with K√(kd/n) + K·kd/n; ∃ C₀ > 0 absolute with n ≥ C₀kd/ε²; reason: absolute constants quantified first; k ∈ [d] (Section 6 intro)
--   - reading: "rank-k approximation" for ρ̂_{≤k} → rank(ρ̂_{≤k}) ≤ k; reason: ρ̂_{≤k} has rank exactly k only when its top k eigenvalues are nonzero
--   - reading: PCA error ε (no range stated) → ε ∈ (0, 1]; reason: trace distances of states are ≤ 1, so ε ≥ 1 is not the regime of the claim; the O(kd/n) term of the first clause gives the "Thus" clause only for bounded ε
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Proposition 6.2, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Proposition 6.2**, arXiv:2607.27117v1, p. 46. (1) There is an absolute constant `K > 0` such that for every
mixed state `ρ ∈ ℂ^{d×d}` with sorted eigenvalues `α₁ ≥ ⋯ ≥ α_d` and every `k ∈ [d]`, where `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`).
with probability at least `0.99`,
`D_tr(ρ, ρ̂_{≤k}) ≤ ½(α_{k+1} + ⋯ + α_d) + K √(kd/n) + K kd/n`
for every choice of `ρ̂_{≤k}` (any ordered eigenbasis of `ρ̂`: ties settled arbitrarily).
(2) Thus there is an absolute `C₀ > 0` such that with `n ≥ C₀ kd/ε²` copies, `ε ∈ (0, 1]`, with
probability at least `0.99`, `ρ̂_{≤k}` is a rank-`k` approximation to `ρ` (rank at most `k`) with
trace distance PCA error `ε` (Definition 6.1): `D_tr(ρ, ρ̂_{≤k}) ≤ ½(α_{k+1} + ⋯ + α_d) + ε`. -/
theorem proposition_6_2 :
    (∃ K : ℝ, 0 < K ∧ ∀ (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        traceDist ρ (topPart (mixEst n p.2) v k) ≤
          (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i + K * Real.sqrt (k * d / n) + K * (k * d / n)} ≥
        ENNReal.ofReal 0.99) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d r n : ℕ) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → C₀ * k * d / ε ^ 2 ≤ n →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        (topPart (mixEst n p.2) v k).rank ≤ k ∧
          traceDist ρ (topPart (mixEst n p.2) v k) ≤ (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i + ε} ≥
        ENNReal.ofReal 0.99) := by sorry

end SpecBeyondKW
