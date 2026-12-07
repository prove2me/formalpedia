-- Prove2me | Theorems.hex_97.hex_a2.Thm_SparseTCount_theorem_5_6
-- name    : SparseTCount.theorem_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:12.532791+00:00
-- url     : https://prove2.me/theorems/97a26afd-c6eb-5645-aa60-b2bf1960e873
-- title:
--   Theorem 5.6 — sparse block encoding needs $\Omega(\sqrt{2^ns(n+\log(1/\varepsilon))}+\log(1/\varepsilon))$ expected T gates
-- statement:
--   Fix constants $0<c_1\le c_2$. There are constants $c>0$ and $c'>0$, depending only on $c_1,c_2$, such that for all $n\ge2$, every integer $4\le s\le2^n$, every normalization $c_1s\le\alpha\le c_2s$ and every $0<\varepsilon_{\mathrm{BE}}\le c$ there is a row- and column-$s$-sparse matrix $A\in\mathbb C^{2^n\times2^n}$ with $|a_{ij}|\le1$ such that every adaptive Clifford+T circuit implementing an $(\alpha,a_{\mathrm{BE}},\varepsilon_{\mathrm{BE}})$-block-encoding of $A$ (any $a_{\mathrm{BE}}$, any workspace) has expected T count, maximized over input states, at least
--   $$c'\Big(\sqrt{2^ns\,(n+\log_2(1/\varepsilon_{\mathrm{BE}}))}+\log_2(1/\varepsilon_{\mathrm{BE}})\Big).$$
--
--   With Lemma 4.6 and Theorem 4.7 this determines the T count of sparse block encoding for normalization $\Theta(s)$.
--
--   Differences from the source:
--   - reading: 'Ω(…)' after 'Fix constants 0 < c₁ ≤ c₂. There exists a constant c > 0 …' → ∀ c₁ c₂, ∃ c > 0, ∃ c' > 0 (both depending only on c₁, c₂), then ∀ n, s, α, ε; the hard A is chosen before a_BE, the workspace and the circuit; reason: the theorem fixes c₁, c₂ first and its Ω may depend on them like c; the proof's hard families do not depend on a_BE ('the ancilla counts may be made equal … by adding unused clean qubits', p. 42)
--   - reading: 'an adaptive Clifford+T circuit implementing an (α, a_BE, ε_BE)-block-encoding'; its expected T count → an adaptive circuit on a_BE + n + w wires whose channel maps X ⊗ |0^w⟩⟨0^w| to U X U† ⊗ |0^w⟩⟨0^w| for a unitary U that is an (α, a_BE, ε)-block-encoding; cost T maximized over inputs with clean workspace; reason: Definition 4.3: 'An adaptive implementation must realize U exactly … Its T count is the expected number of T gates, maximized over input states'; as a channel identity U is fixed up to a global phase, which the proof of Lemma 5.7 allows (φ_A)
--   - encoding: ‖A − α(⟨0^a| ⊗ I)U(|0^a⟩ ⊗ I)‖ ≤ ε → IsBlockEncoding U α ε A: U unitary on a + n qubits (ancillas first) and specNorm (A − α·block U) ≤ ε; reason: Definition 4.3 with the operator norm
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Theorem 5.6, p. 40

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits
import Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding

namespace SparseTCount

open QAlgorithms

/-- Theorem 5.6 (arXiv:2607.28260v2, p. 40). Fix constants `0 < c₁ ≤ c₂`. There are constants
`c > 0` and `c' > 0` (depending only on `c₁, c₂`) such that for all `n ≥ 2`, every integer
`4 ≤ s ≤ 2^n`, every normalization `c₁ s ≤ α ≤ c₂ s` and every `0 < ε ≤ c` there is a complex
row- and column-`s`-sparse `2^n × 2^n` matrix `A` with `|a_ij| ≤ 1` such that every adaptive
Clifford+T circuit (any workspace) realizing an `(α, a_BE, ε)`-block-encoding of `A` (any `a_BE`)
has expected T count, maximized over input states, at least
`c' (√(2^n s (n + log₂(1/ε))) + log₂(1/ε))`. -/
theorem theorem_5_6 :
    ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₂ → ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ, 0 < c' ∧
      ∀ n : ℕ, 2 ≤ n → ∀ s : ℕ, 4 ≤ s → s ≤ 2 ^ n →
        ∀ α : ℝ, c₁ * s ≤ α → α ≤ c₂ * s → ∀ ε : ℝ, 0 < ε → ε ≤ c →
          ∃ A : Matrix (Qubits n) (Qubits n) ℂ, IsRowColSparse A s ∧ (∀ i j, ‖A i j‖ ≤ 1) ∧
            ∀ (aBE w : ℕ) (U : Matrix (Qubits (aBE + n)) (Qubits (aBE + n)) ℂ)
              (𝒜 : ACircuit (aBE + n + w)),
              IsBlockEncoding U α ε A → RealizesA 𝒜 U →
              c' * (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (1 / ε))) + Real.logb 2 (1 / ε)) ≤
                expTOn 𝒜 (cleanWork (aBE + n) w) := by sorry

end SparseTCount
