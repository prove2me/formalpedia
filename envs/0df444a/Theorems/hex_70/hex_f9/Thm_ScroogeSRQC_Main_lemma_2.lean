-- Prove2me | Theorems.hex_70.hex_f9.Thm_ScroogeSRQC_Main_lemma_2
-- name    : ScroogeSRQC.Main.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:54.643513+00:00
-- url     : https://prove2.me/theorems/70f93732-90fe-551b-be0e-2d28a4e81bae
-- title:
--   Lemma 2 — $\mathcal D_\rho$ is uniform over $\{U(|0^k\rangle\otimes|\phi\rangle)\}$
-- statement:
--   **Lemma 2.** Let $\rho$ be an $n$-qubit mixed stabilizer state with independent stabilizer generators $g_1,\dots,g_k$, i.e. $\rho=2^{-n}\sum_{T\subseteq[k]}\prod_{j\in T}g_j$ with commuting signed Paulis $g_j$ none of whose nonempty products equals $\pm I$. Let $U$ be an $n$-qubit Clifford unitary with
--   $$\{UZ_jU^\dagger:j\in\{1,\dots,k\}\}=\{g_1,\dots,g_k\}.$$
--   Then the stabilizer Scrooge distribution defined by $\rho$ is the uniform distribution over the set of states
--   $$\{U(|0^k\rangle\otimes|\phi\rangle):|\phi\rangle\text{ an }(n-k)\text{-qubit stabilizer state}\}.$$
--   This holds for $\mathcal D_\rho$ built from any stabilizer purification of $\rho$.
--
--   Lemma 2 identifies $\mathcal D_\rho$ with the uniform distribution over the codewords of the stabilizer code represented by $\rho$, and underlies Lemmas 3–4, Theorem 3 and the analysis of Appendix C 4.
--
--   Differences from the source:
--   - encoding: n qubits, the first k of which carry |0^k⟩ → the register Fin k ⊕ Fin l with n = k + l; reason: relabelling of qubits; same instances
--   - encoding: 'independent stabilizer generators {g_1, …, g_k}' of a mixed stabilizer state → commuting signed Paulis with no nonempty product equal to ±I, and ρ = 2^{−n} Σ_{T ⊆ [k]} Π_{j∈T} g_j; reason: this is the definition of a mixed stabilizer state whose stabilizer group is generated independently by the g_j (PDF pp. 33, (C1))
--   - encoding: states and 'the uniform distribution over the set {U(|0^k⟩ ⊗ |φ⟩)}' → rank-one projectors; the uniform weight on the finite set of distinct projectors; reason: states are defined up to global phase
--   - reading: Definition 2: 'let |Ψ^ρ_AB⟩ be any stabilizer purification' → the conclusion for the mission's D_ρ and for D_ρ built from every stabilizer purification (any ancilla size); reason: Definition 2 allows any purification; the lemma is claimed for the distribution so defined
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF p. 33, Lemma 2

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Lemma 2** (arXiv:2608.12255v1, Appendix C 1, PDF p. 33). Let `ρ` be an `n`-qubit mixed
stabilizer state (`n = k + l`, qubits ordered as the first `k` then the last `l`) with
independent commuting stabilizer generators `g₁, …, g_k` (no nonempty product of them is `±I`),
`ρ = 2^{-n} Σ_{T ⊆ [k]} Π_{j ∈ T} g_j`. Let `U` be an `n`-qubit Clifford unitary with
`{U Z_j U† : j ∈ [k]} = {g₁, …, g_k}`. Then the stabilizer Scrooge distribution defined by `ρ`
(through any stabilizer purification) is the uniform distribution over the set of states
`{U(|0^k⟩ ⊗ |φ⟩) : |φ⟩ an (n-k)-qubit stabilizer state}`. -/
theorem lemma_2 (k l : ℕ) (ρ : Matrix ((Fin k ⊕ Fin l) → Bool) ((Fin k ⊕ Fin l) → Bool) ℂ)
    (gs : Fin k → Matrix ((Fin k ⊕ Fin l) → Bool) ((Fin k ⊕ Fin l) → Bool) ℂ)
    (hP : ∀ j, IsSignedPauli (gs j)) (hcomm : ∀ i j, gs i * gs j = gs j * gs i)
    (hind : ∀ T : Finset (Fin k), T.Nonempty → subsetProd gs T ≠ 1 ∧ subsetProd gs T ≠ -1)
    (hρ : ρ = ((2 : ℂ) ^ (k + l))⁻¹ • ∑ T : Finset (Fin k), subsetProd gs T)
    (U : Matrix ((Fin k ⊕ Fin l) → Bool) ((Fin k ⊕ Fin l) → Bool) ℂ) (hU : IsClifford U)
    (hUZ : Set.range (fun j : Fin k => U * zAt (Sum.inl j) * Uᴴ) = Set.range gs) :
    let X := {P | ∃ φ : (Fin l → Bool) → ℂ, IsStabState φ ∧ P = proj (U *ᵥ zeroTensor φ)}
    stabScrooge ρ = unifOn X ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (Ψ : ((Fin k ⊕ Fin l) ⊕ R → Bool) → ℂ),
        IsStabPurification ρ Ψ → stabScroogeOf Ψ = unifOn X := by sorry

end ScroogeSRQC.Main
