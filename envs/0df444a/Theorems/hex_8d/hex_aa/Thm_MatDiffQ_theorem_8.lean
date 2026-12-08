-- Prove2me | Theorems.hex_8d.hex_aa.Thm_MatDiffQ_theorem_8
-- name    : MatDiffQ.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:03.473853+00:00
-- url     : https://prove2.me/theorems/8daa6ab2-a0d7-571c-80ea-ec193207bde1
-- title:
--   Theorem 8 — LCHS history-state preparation: 1 U_x query, O(ta log(1/ϵ)) controlled U_A queries; N_ξA = O(a∫e^{2sξ} + Re^{2tξ})
-- statement:
--   (i) There is a universal $C_1$ such that for $a\ge\|A\|$, $t>0$ with $M=\lceil ta\rceil>1$, $R\ge1$ and $\mathrm{lognorm}(A)\le\xi_A$: $N_{\xi A}=\sum_{m<M}e^{2tm\xi_A/M}+Re^{2t\xi_A}\le C_1(a\int_0^te^{2s\xi_A}ds+Re^{2t\xi_A})$. (ii) There are universal $C_0,\kappa$ such that for all $n,\mathrm{nanc}$, $a>0$, $t>0$ with $M=\lceil ta\rceil>1$, $R\ge1$, known $\xi_A$ and $\epsilon_{\rm hist}>0$ there is a circuit with at most one query to $U_x$, at most $C_0\,ta\,\ell(1/\epsilon_{\rm hist})$ queries to (controlled) $U_A$ and inverse and at most $C_0(ta+R)\ell(1/\epsilon_{\rm hist})^{5/2}\Lambda^\kappa(1+\mathrm{nanc})$ additional gates ($\Lambda$ over $t,a,R,\epsilon_{\rm hist},2^n,2^{\mathrm{nanc}}$) such that for every $A$ with $0<\|A\|$, $\mathrm{lognorm}(A)\le\xi_A$, every block-encoding $U_A$ of $A/a$ and every $U_x|0\rangle=|x_{\rm in}\rangle$, $U|0\rangle_f|0\rangle_{\rm clock}|0\rangle_{\rm hist}$ is within $\epsilon_{\rm hist}$ of $|0\rangle_fN_{\xi A}^{-1/2}(\sum_{m<M}|m\rangle e^{tmA/M}|x_{\rm in}\rangle+\sum_{m=M}^{M+R-1}|m\rangle e^{tA}|x_{\rm in}\rangle)+|0^\perp\rangle$.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: Õ(g) / 'polylogarithmic factors' → ≤ C₀ · g · Λ^κ with universal C₀, κ and Λ = ∑ₓ (ℓ(x) + ℓ(1/x)) over t, a, R, ϵ_hist, 2ⁿ, 2^{nanc}; reason: R3: the hidden factors are polylogarithmic in the statement's parameters, N and 2^{nanc} (the poly(n) of p. 2)
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - encoding: U|0⟩_a|0⟩_clock|0⟩_hist ≈ (target) + |0⊥⟩, with |0⊥⟩ orthogonal to |0⟩_a → the component of U|0⟩ on which all flag/work wires are 0 is within ϵ of the target (`PrepWithin`); reason: the best |0⊥⟩ is the flag-≠0 component of U|0⟩, so the two conditions are equivalent
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: 'using 1 query to U_x' → at most one query to U_x; reason: an upper bound on resources
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 8, p. 17

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 8** (History state preparation via LCHS (time-independent);
arXiv:2605.16195v1, p. 17). Let `a ≥ ‖A‖ > 0`, `M = ⌈ta⌉ > 1`, `R ≥ 1`, `ξ_A` a known upper
bound on the log-norm of `A`.
(i) (A54) `N_{ξA} = ∑_{m<M} e^{2tmξ_A/M} + R e^{2tξ_A} ∈ O(a ∫₀ᵗ ds e^{2sξ_A} + R e^{2tξ_A})`.
(ii) `U_hist^{(LCHS)}|0⟩_f|0⟩_clock|0⟩_hist = |0⟩_f N_{ξA}^{−1/2} (∑_{m<M} |m⟩ e^{tmA/M}|x_in⟩ +
∑_{m=M}^{M+R−1} |m⟩ e^{tA}|x_in⟩) + |0⊥⟩` can be implemented within `ϵ_hist` in Euclidean
distance using 1 query to `U_x`, `O(ta log(1/ϵ_hist))` queries to controlled-`U_A` and its
inverse, and `Õ((ta + R) log^{5/2}(1/ϵ_hist))` additional primitive gates (`Õ` as `Λ^κ` over
`t, a, R, ϵ_hist, N = 2ⁿ, 2^{nanc}`; gate count with the factor `1 + nanc`). -/
theorem theorem_8 :
    (∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℂ) (a t ξ : ℝ)
        (R : ℕ), 0 < a → specNorm A ≤ a → 0 < t → 1 < ⌈t * a⌉₊ → 1 ≤ R → LogNormLE A ξ →
        normXi ξ t ⌈t * a⌉₊ R ≤ C₁ * (a * intExp2 ξ t + R * Real.exp (2 * t * ξ))) ∧
    (∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (a t ξ : ℝ) (R : ℕ) (ε : ℝ),
        0 < a → 0 < t → 1 < ⌈t * a⌉₊ → 1 ≤ R → 0 < ε →
        ∃ (f : ℕ) (gs : List (Gate Orc (width n nanc) ((n + Nat.clog 2 (⌈t * a⌉₊ + R)) + f))),
          queries gs .phi ≤ 1 ∧ queries gs .B = 0 ∧ queries gs .C = 0 ∧ queries gs .D = 0 ∧
          queries gs .psi = 0 ∧
          (queries gs .A : ℝ) ≤ C₀ * (t * a) * ell (1 / ε) ∧
          (gateCount gs : ℝ) ≤
            C₀ * (t * a + R) * ell (1 / ε) ^ ((5 : ℝ) / 2) *
              polyLogArg [t, a, (R : ℝ), ε, (2 : ℝ) ^ n, (2 : ℝ) ^ nanc] ^ κ * (1 + nanc) ∧
          ∀ (A : Op n) (x : Bits n → ℂ) (O : ∀ j, Op (width n nanc j)),
            0 < specNorm A → LogNormLE A ξ → IsBlockEncoding (k := n) (a := nanc) a 0 (O .A) A →
            IsStatePrep (w := n) (O .phi) x →
            PrepWithin (runMat O gs)
              (fun q => ((Real.sqrt (normXi ξ t ⌈t * a⌉₊ R))⁻¹ : ℂ) *
                histVec A t ⌈t * a⌉₊ R x q) ε) := by sorry

end MatDiffQ
