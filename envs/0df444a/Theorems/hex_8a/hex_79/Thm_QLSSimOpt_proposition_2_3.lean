-- Prove2me | Theorems.hex_8a.hex_79.Thm_QLSSimOpt_proposition_2_3
-- name    : QLSSimOpt.proposition_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:53.537406+00:00
-- url     : https://prove2.me/theorems/8a790cc4-c738-5d67-bd23-20460907d804
-- title:
--   Proposition 2.3 — the Hermitian dilation (2) is a normalized relaxed input; three runs recover an ε-solution; costs transfer
-- statement:
--   Let $(A,b,U_A,U_b,\alpha,a,\kappa,\hat s,\varepsilon)$ be an input of Problem 2.2 (dimension $d$, data register of $n=\lceil\log_2 d\rceil$ qubits) except that the estimate satisfies the relaxed bounds $3\alpha\|A^{-1}b\|/8\le\hat s\le5\alpha\|A^{-1}b\|/2$, and let $\hat A=\begin{pmatrix}0&A/\alpha\\A^\dagger/\alpha&0\end{pmatrix}$, $\hat b=(b,0)^\top$, $U_{\hat A}=\begin{pmatrix}0&U_A\\U_A^\dagger&0\end{pmatrix}$, $U_{\hat b}=I\otimes U_b$ as in (2), the block structure in a new system qubit placed as the first wire of the data register.
--
--   1. $\hat A$ is Hermitian and invertible, $U_{\hat A}$ is an exact $(1,a,0)$-block-encoding of $\hat A$, $U_{\hat b}$ prepares $|\hat b\rangle$ and $\|\hat b\|=1$, $\|\hat A\|\le1$, $\|\hat A^{-1}\|\le\kappa$, $3\|\hat A^{-1}\hat b\|/8\le\hat s\le5\|\hat A^{-1}\hat b\|/2$, and $0<\varepsilon/2<1/2$.
--   2. There is an absolute constant $C>0$ such that for every $d$, $a$ and every algorithm $\mathcal A'$ for the dilated system (oracles $U_{\hat A}$ on $a+1+n$ wires, $U_{\hat b}$ on $1+n$ wires) there is an algorithm $\mathcal A$ for the original system with at most $C(g+q_A+q_b)$ extra gates, where $g,q_A,q_b$ are the largest numbers of extra gates, $U_{\hat A}$-queries and $U_{\hat b}$-queries on any path of $\mathcal A'$, and such that on every relaxed input as above: $Q_A(\mathcal A,I)\le C\,Q_A(\mathcal A',\hat I)$, $Q_b(\mathcal A,I)\le C\,Q_b(\mathcal A',\hat I)$, and, if $\mathcal A'$ on $\hat I=(U_{\hat A},U_{\hat b})$ succeeds with probability at least $2/3$ with pure conditional output $|\tilde y\rangle$, $\|\tilde y-\hat A^{-1}\hat b/\|\hat A^{-1}\hat b\|\|\le\varepsilon/2$, then $\mathcal A$ on $I$ succeeds with probability **greater than** $2/3$ with pure conditional output $|\tilde x\rangle$, $\|\tilde x-A^{-1}b/\|A^{-1}b\|\|\le\varepsilon$.
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - reading: bullets 2-3: "at most three independent runs of the algorithm, each followed by measurement of the first system qubit … the resulting costs are O(q_A), O(q_b), O(g + q_A + q_b)" → there exists an algorithm 𝒜, built from 𝒜′ alone (before the instance), with the success/error transfer and the three cost bounds; the paper's three-run algorithm is the intended witness; reason: the proposition asserts these guarantees of the derived algorithm (proof, p. 7); stating them for an existentially chosen derived algorithm keeps every clause
--   - reading: q_A, q_b, g: the costs of "one run" → gate bound with the static counts g = `maxGates`, q_A, q_b = `maxQueries` of 𝒜′ (largest over all paths); query bounds instance-wise, Q(𝒜, I) ≤ C·Q(𝒜′, Î); reason: the extra-gate count of an algorithm is a static quantity, the query counts are run-wise (Section 6)
--   - encoding: U_Â on "one extra system qubit" and U_b̂ = I ⊗ U_b → the system qubit is the first wire of the (1 + ⌈log₂ d⌉)-qubit data register (`dilEmb`), b̂ in its |0⟩ block; U_Â acts on a signal wires then 1 + n data wires; reason: a fixed placement of the system qubit; same operators
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
--   - reading: "quantum algorithm" with queries, extra one- and two-qubit gates and qubits (§2.3, p. 8; Section 6, p. 25) → `QueryAlg`: a finite tree of extra gates (any one- or two-qubit unitary), queries (U_A, U_b, their adjoints, each possibly controlled by one wire; one query each), single-wire computational-basis measurements selecting the subtree, and leaves with a classical flag and output wires; Q_A, Q_b = `queries` = the largest count in any run of positive probability on the given oracles; extra gates = `maxGates` (largest over all root-to-leaf paths); qubits = `N`; reason: the resource conventions of §2.3 and the run-wise query counts of Section 6; adaptive algorithms with intermediate measurements and heralded flags are all instances
--   - reading: "outputs |x̃⟩ with probability at least 2/3 such that ‖x̃ − A⁻¹b/‖A⁻¹b‖‖ ≤ ε" → heralded success probability ≥ 2/3, and the conditional output density matrix on the data register equals |x̃⟩⟨x̃| for some x̃ with ‖x̃ − embedded A⁻¹b/‖A⁻¹b‖‖ ≤ ε; reason: the proof returns the first accepted run and every accepted run leaves D in the same pure state (p. 24); x̃ may carry any phase
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 2.3, p. 6

import Mathlib
import Definitions.hex_12.hex_f4.Def_QLSSimOpt_Problem

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 2.3 (normalization and Hermitian reduction), arXiv:2609.33686v1, pp. 6–7.
(1) For every input of Problem 2.2 with the relaxed estimate, the dilation (2) is an input with
`α = 1`, error `ε/2` and the relaxed estimate: `Â` Hermitian and invertible, `U_Â` an exact
`(1, a, 0)`-block-encoding of `Â`, `U_b̂` prepares `|b̂⟩`, `‖Â‖ ≤ 1`, `‖Â⁻¹‖ ≤ κ`,
`3‖Â⁻¹b̂‖/8 ≤ ŝ ≤ 5‖Â⁻¹b̂‖/2`.
(2)–(3) There is an absolute `C` such that every algorithm `𝒜'` for the dilated system yields an
algorithm `𝒜` for the original one (≤ three runs of `𝒜'`, each followed by measuring the first system
qubit) with at most `C(g + q_A + q_b)` extra gates, `Q_A(𝒜, I) ≤ C·Q_A(𝒜', Î)`,
`Q_b(𝒜, I) ≤ C·Q_b(𝒜', Î)`, and: if `𝒜'` succeeds on `Î` with probability `≥ 2/3` and pure output
`ỹ` within `ε/2` of `Â⁻¹b̂/‖Â⁻¹b̂‖`, then `𝒜` succeeds on `I` with probability `> 2/3` and pure
output `x̃` within `ε` of `A⁻¹b/‖A⁻¹b‖`. -/
theorem proposition_2_3 :
    (∀ (d a : ℕ) (α κ ŝ ε : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
        (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
        (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
        IsQLSInput (3 / 8) (5 / 2) α κ ŝ ε A b UA Ub →
          (dilA α A).IsHermitian ∧ IsUnit (dilA α A) ∧
          IsBlockEncOn (dilEmb d) 1 0 (dilUA UA) (dilA α A) ∧
          IsStatePrepOn (dilEmb d) (dilUb Ub) (dilB b) ∧ ‖dilB b‖ = 1 ∧
          specNorm (dilA α A) ≤ 1 ∧ 1 * specNorm (dilA α A)⁻¹ ≤ κ ∧
          3 * (1 * ‖act (dilA α A)⁻¹ (dilB b)‖) / 8 ≤ ŝ ∧
          ŝ ≤ 5 * (1 * ‖act (dilA α A)⁻¹ (dilB b)‖) / 2 ∧
          0 < ε / 2 ∧ ε / 2 < 1 / 2) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (d a : ℕ) (𝒜' : QLSAlg a (1 + Nat.clog 2 d)), ∃ 𝒜 : QLSAlg a (Nat.clog 2 d),
        (𝒜.maxGates : ℝ) ≤
            C * (𝒜'.maxGates + 𝒜'.maxQueries .mat + 𝒜'.maxQueries .vec) ∧
        ∀ (α κ ŝ ε : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
          IsQLSInput (3 / 8) (5 / 2) α κ ŝ ε A b UA Ub →
            (𝒜.queries (qlsOrc UA Ub) .mat : ℝ) ≤
                C * 𝒜'.queries (qlsOrc (dilUA UA) (dilUb Ub)) .mat ∧
            (𝒜.queries (qlsOrc UA Ub) .vec : ℝ) ≤
                C * 𝒜'.queries (qlsOrc (dilUA UA) (dilUb Ub)) .vec ∧
            (2 / 3 ≤ 𝒜'.successProb (qlsOrc (dilUA UA) (dilUb Ub)) →
              (∃ yt : EuclideanSpace ℂ (Qubits (1 + Nat.clog 2 d)),
                𝒜'.condOutput (qlsOrc (dilUA UA) (dilUb Ub)) = pureDensity yt ∧
                ‖yt - embedVec (dilEmb d) (normalizedVec (act (dilA α A)⁻¹ (dilB b)))‖ ≤ ε / 2) →
              2 / 3 < 𝒜.successProb (qlsOrc UA Ub) ∧
              ∃ xt : EuclideanSpace ℂ (Qubits (Nat.clog 2 d)),
                𝒜.condOutput (qlsOrc UA Ub) = pureDensity xt ∧ ‖xt - solutionState A b‖ ≤ ε)) := by sorry

end QLSSimOpt
