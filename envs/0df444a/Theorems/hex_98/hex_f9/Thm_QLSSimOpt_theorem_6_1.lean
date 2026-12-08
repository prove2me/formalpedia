-- Prove2me | Theorems.hex_98.hex_f9.Thm_QLSSimOpt_theorem_6_1
-- name    : QLSSimOpt.theorem_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:51.379397+00:00
-- url     : https://prove2.me/theorems/98f9bfc8-95cf-5fd3-847a-a7d86b2b6b47
-- title:
--   Theorem 6.1 — same-instance lower bounds: one real Hermitian input forces Ω(κ log(1/ε)) matrix and Ω(κ/ŝ) vector queries
-- statement:
--   There are absolute constants $\kappa_0\ge4$, $\varepsilon_0>0$, $c>0$, $C$ and a number $a_0$ of signal qubits such that for every $\kappa\ge\kappa_0$, $0<\varepsilon\le\varepsilon_0$ and $1\le\hat s\le\kappa$ there is a dimension $d\le C\kappa\log(1/\varepsilon)$ with the following property. Let $a\ge a_0$ and let $\mathcal A$ be any quantum query algorithm (oracles $U_A$ on $a+\lceil\log_2 d\rceil$ qubits, $U_b$ on $\lceil\log_2 d\rceil$ qubits) that solves every Hermitian input of dimension $d$ with $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, $\|b\|=1$, $\|A^{-1}b\|/2\le\hat s\le2\|A^{-1}b\|$, $U_A$ an exact $(1,a,0)$-block-encoding of $A$ and $U_b|0\rangle=|b\rangle$: it succeeds with probability at least $2/3$ and, conditioned on success, its output $\rho$ satisfies $D_{\rm tr}(\rho,|x\rangle\langle x|)\le\varepsilon$, $x=A^{-1}b/\|A^{-1}b\|$. Then there is a single such input $I_*$, whose matrix is real Hermitian with $\|A\|=1$ and $\|A^{-1}\|=\kappa$ (dimension $d\le C\kappa\log(1/\varepsilon)$, exact block-encoding with $a$ signal qubits, so $a_0$ of them when $a=a_0$), for which $Q_A(\mathcal A,I_*)\ge c\kappa\log(1/\varepsilon)$ and $Q_b(\mathcal A,I_*)\ge c\kappa/\hat s$.
--
--   Differences from the source:
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - generalization: "solves every Hermitian input" (all dimensions) → the hypothesis on 𝒜 only asks it to solve the inputs of the one dimension d (and its own a) chosen before 𝒜; reason: a weaker hypothesis on the solver gives a stronger lower bound; an algorithm solving every dimension in particular solves dimension d, so the paper's statement follows
--   - generalization: "where a = O(1)" → every number a ≥ a₀ of signal qubits, for one absolute a₀ chosen with κ₀, ε₀ (the constants c, C do not depend on a); reason: the hard instance has an exact block-encoding with a constant number a₀ of signal qubits (Proposition 6.4, item 2, and the last sentence of the theorem), so the theorem concerns solvers accepting a ≥ a₀ signal qubits; padding that encoding with extra signal qubits keeps it exact, and every constant a ≥ a₀ is an instance
--   - reading: Q_A(𝒜, I), Q_b(𝒜, I): "the largest numbers of matrix and vector queries, respectively, in any run on I" (p. 25) → the maxima over runs of positive probability on that very input (`queries`), not the worst case over inputs; reason: the "same-instance" claim; runs of probability zero do not occur on I
--   - reading: "dimension O(κ log(1/ε))" → d ≤ Cκ log(1/ε) for an absolute C; reason: absolute-constant reading
--   - encoding: "real Hermitian" → Hermitian (class membership) with every entry of imaginary part 0; reason: same
--   - reading: "quantum algorithm" with queries, extra one- and two-qubit gates and qubits (§2.3, p. 8; Section 6, p. 25) → `QueryAlg`: a finite tree of extra gates (any one- or two-qubit unitary), queries (U_A, U_b, their adjoints, each possibly controlled by one wire; one query each), single-wire computational-basis measurements selecting the subtree, and leaves with a classical flag and output wires; Q_A, Q_b = `queries` = the largest count in any run of positive probability on the given oracles; extra gates = `maxGates` (largest over all root-to-leaf paths); qubits = `N`; reason: the resource conventions of §2.3 and the run-wise query counts of Section 6; adaptive algorithms with intermediate measurements and heralded flags are all instances
--   - reading: mixed conditional outputs with a heralded classical success flag (§2.3, p. 8) → success probability = probability of the leaf flag `true`; ρ = `condOutput`; D_tr = ½‖·‖₁ (published `traceDistance`); reason: the lower-bound output convention of §2.3
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
--   - encoding: log (natural, §2.1) → `Real.log`; log(1/ε) > log 2 > 0 on 0 < ε < 1/2, log d = 0 at d = 1, log κ ≥ log 2; reason: same values on the stated domains
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Theorem 6.1, p. 25

import Mathlib
import Definitions.hex_12.hex_f4.Def_QLSSimOpt_Problem

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Theorem 6.1 (same-instance query lower bounds), arXiv:2609.33686v1, p. 25. There are absolute
constants `κ₀ ≥ 4`, `ε₀ > 0`, `c > 0`, `C` and a number `a₀` of signal qubits such that for every
`κ ≥ κ₀`, `0 < ε ≤ ε₀`, `1 ≤ ŝ ≤ κ` there is a dimension `d ≤ Cκ log(1/ε)` such that for every number
`a ≥ a₀` of signal qubits every algorithm solving the Hermitian promise class of dimension `d`
(exact `(1, a, 0)`-block-encodings, success
`≥ 2/3`, conditional trace-distance error `≤ ε`) has, on one input `I_*` of the class whose matrix is
real Hermitian with `‖A‖ = 1` and `‖A⁻¹‖ = κ`, both `Q_A(𝒜, I_*) ≥ cκ log(1/ε)` and
`Q_b(𝒜, I_*) ≥ cκ/ŝ`. -/
theorem theorem_6_1 :
    ∃ (κ₀ ε₀ c C : ℝ) (a₀ : ℕ), 4 ≤ κ₀ ∧ 0 < ε₀ ∧ 0 < c ∧
      ∀ κ ε ŝ : ℝ, κ₀ ≤ κ → 0 < ε → ε ≤ ε₀ → 1 ≤ ŝ → ŝ ≤ κ →
        ∃ d : ℕ, (d : ℝ) ≤ C * κ * Real.log (1 / ε) ∧
          ∀ (a : ℕ), a₀ ≤ a → ∀ 𝒜 : QLSAlg a (Nat.clog 2 d), SolvesHermClass 𝒜 κ ŝ ε →
            ∃ (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
              (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
              (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
              InHermClass κ ŝ A b UA Ub ∧ (∀ i j, (A i j).im = 0) ∧
              specNorm A = 1 ∧ specNorm A⁻¹ = κ ∧
              c * κ * Real.log (1 / ε) ≤ (𝒜.queries (qlsOrc UA Ub) .mat : ℝ) ∧
              c * κ / ŝ ≤ (𝒜.queries (qlsOrc UA Ub) .vec : ℝ) := by sorry

end QLSSimOpt
