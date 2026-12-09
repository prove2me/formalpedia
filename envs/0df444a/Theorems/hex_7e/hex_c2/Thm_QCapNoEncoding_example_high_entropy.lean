-- Prove2me | Theorems.hex_7e.hex_c2.Thm_QCapNoEncoding_example_high_entropy
-- name    : QCapNoEncoding.example_high_entropy
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:40.020548+00:00
-- url     : https://prove2.me/theorems/7ec29c84-033b-5e7c-83b3-50eb644dae19
-- title:
--   Example (Sec. I, p. 3) (corrected: $H_2$ typo $1-\epsilon'\to1-\epsilon$) — a state of fidelity $1-\epsilon$ with $|\psi\rangle$ and entropy $H_2(\epsilon)+\epsilon\log n$
-- statement:
--   Let $\epsilon\in[0,1]$, $n\ge1$, $\psi$ a unit vector in a finite-dimensional space, and $|1\rangle,\dots,|n\rangle$ orthonormal vectors orthogonal to $\psi$. The density matrix
--   $$\rho=(1-\epsilon)|\psi\rangle\langle\psi|+\frac\epsilon n\sum_{i=1}^n|i\rangle\langle i|$$
--   has entropy $S(\rho)=H_2(\epsilon)+\epsilon\log_2n$ (bits) and fidelity $\langle\psi|\rho|\psi\rangle=1-\epsilon$ relative to $|\psi\rangle$, where $H_2(\epsilon)=-\epsilon\log_2\epsilon-(1-\epsilon)\log_2(1-\epsilon)$ with $0\log0=0$.
--
--   Differences from the source:
--   - correction: H2(ε) = −ε log2(ε) − (1−ε) log2(1−ε′) (p. 3, a prime on the last ε) → H2(ε) = −ε log2 ε − (1−ε) log2(1−ε) (binEntropy2); reason: typo: ε′ is not defined in Sec. I (it appears only in the proof of Lemma 2, p. 8), the sentence calls H2 'the binary entropy function', and S(ρ) = H2(ε) + ε log n holds only with (1−ε): the eigenvalues of ρ are 1−ε once and ε/n n times; with ε′ ≠ ε the printed formula is false (e.g. ε = 1/2, n = 1, ε′ = 0 gives 1/2 ≠ 1 = S(ρ))
--   - reading: 'for any ε and any n' → ε ∈ [0, 1] and n ≥ 1; reason: ρ is a density matrix (the object of the sentence) exactly when ε ∈ [0, 1], and the sum over i = 1..n with weight ε/n needs n ≥ 1
--   - reading: 'fidelity 1−ε relative to |ψ⟩' → ⟨ψ|ρ|ψ⟩ = 1 − ε; reason: the paper's fidelity with a pure state is the squared overlap (Eq. (14), p. 7)
--   - reading: log (base not written in the displayed bound) → Real.logb 2 (log base 2); reason: the paper works in bits throughout: H2 is written with log2 (p. 3) and the erasure capacity 1 - 2p is in qubits
--   - encoding: finite-dimensional Hilbert spaces → finite index types ι, vectors as functions to C and operators as matrices; reason: Lean convention; an empty type makes the hypotheses unsatisfiable (no unit vector or density operator exists), so no instance is added or lost
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Example (Sec. I, p. 3), p. 3

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Example (Sec. I, p. 3): for `ε ∈ [0, 1]`, `n ≥ 1`, a unit vector `ψ` and orthonormal vectors
`|1⟩, …, |n⟩` orthogonal to `ψ` (in any finite-dimensional space `ℂ^ι`), the density matrix
`ρ = (1 − ε)|ψ⟩⟨ψ| + (ε/n) Σᵢ |i⟩⟨i|` has entropy `S(ρ) = H2(ε) + ε log₂ n` (bits) and fidelity
`⟨ψ|ρ|ψ⟩ = 1 − ε` relative to `ψ`. -/
theorem example_high_entropy {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (n : ℕ) (hn : 1 ≤ n) (ψ : ι → ℂ) (hψ : IsUnitVec ψ) (e : Fin n → ι → ℂ)
    (he : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (hψe : ∀ i, star ψ ⬝ᵥ e i = 0) :
    entropy (((1 - ε : ℝ) : ℂ) • proj ψ + ((ε / n : ℝ) : ℂ) • ∑ i, proj (e i)) =
        binEntropy2 ε + ε * Real.logb 2 n ∧
      expect ψ (((1 - ε : ℝ) : ℂ) • proj ψ + ((ε / n : ℝ) : ℂ) • ∑ i, proj (e i)) = 1 - ε := by sorry

end QCapNoEncoding
