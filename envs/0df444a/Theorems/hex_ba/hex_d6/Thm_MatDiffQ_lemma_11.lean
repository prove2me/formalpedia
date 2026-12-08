-- Prove2me | Theorems.hex_ba.hex_d6.Thm_MatDiffQ_lemma_11
-- name    : MatDiffQ.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:12.621341+00:00
-- url     : https://prove2.me/theorems/bad60349-265e-5aa3-b51b-51f7efc3f07c
-- title:
--   Lemma 11 — block-encoding of I_{C,D} with λ ≤ max{che², d/R} (corrected: + log(M+R) gates for the clock)
-- statement:
--   There is a universal $C_0$ such that for all $n,\mathrm{nanc}$, $a,b,c,d>0$, $t>0$, $M,R\ge1$ with $h=t/M\le\min\{1/a,1/b\}$ and $\epsilon'_{\rm be}>0$ there are $\lambda\le\max\{che^2,d/R\}$, $K\ge1$ with $2K\le C_0\ell(\lambda/\epsilon'_{\rm be})/\ell(\ell(\lambda/\epsilon'_{\rm be}))$ and a circuit on $n+\lceil\log_2(M+R)\rceil+(2K+1)\mathrm{nanc}+2\lceil\log_2K\rceil+1$ qubits with $K$ queries to $U_A$, $K$ to $U_B$, one to $U_C$, one to $U_D$, at most $C_0(K^2\ell(\lambda/\epsilon'_{\rm be})+\ell(M+R))$ and at most $C_0(\ell(\lambda/\epsilon'_{\rm be})^3+\ell(M+R))$ additional gates, that for all exact block-encodings $U_A,U_B,U_C,U_D$ of $A/a,B/b,C/c,D/d$ is a $(\lambda,(2K+1)\mathrm{nanc}+2\lceil\log_2K\rceil+1,\epsilon'_{\rm be})$-block-encoding of $I_{C,D}=\sum_{m<M}|m\rangle\langle m|\otimes I_C+\sum_{m=M}^{M+R-1}|m\rangle\langle m|\otimes D/R$ (on the clock values $<M+R$).
--
--   Differences from the source:
--   - correction: O(K² log(λ/ϵ′_be)) ⊆ O(log³(λ/ϵ′_be)) gates → O(K² log(λ/ϵ′_be)) ⊆ O(log³(λ/ϵ′_be)) gates plus an additive ℓ(M+R) (clock register); reason: P3: a circuit of g gates and q queries can depend on at most 2g + q·(width+1) wires; with identity oracles the target separates clock value 0 from the other values of an arbitrarily large clock register, so Ω(log(M+R)) gates are needed while the printed bound is constant (DISPROOF.md); the paper counts this cost in Lemma 7 (U_frac, O(log((M+R)/ϵ)))
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: (A80): I_{C,D} = ∑_{m=0}^{M} |m⟩⟨m| ⊗ I_C + ∑_{m=M+1}^{M+R} |m⟩⟨m| ⊗ D/R → Eq. (8)'s indexing: m < M and M ≤ m < M+R; reason: (A80) is off by one against Eq. (8) and the proof's (A85)
--   - reading: 'without loss of generality d/R ≥ che²' (proof) → no such hypothesis: all d, R; reason: the statement has no such hypothesis
--   - reading: a ≥ 0 ancilla qubits → nanc ancilla qubits (R8); reason: R8
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - encoding: a ≥ ‖A‖, b ≥ ‖B‖, c ≥ ‖C‖, d ≥ ‖D‖, unit ϕ, ψ → not stated separately: an exact block-encoding of A/a forces ‖A‖ ≤ a and U_ϕ|0⟩ = ϕ forces ‖ϕ‖ = 1; reason: each hypothesis is implied by the access hypothesis; same instances
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 11, p. 21

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 11** (Block-encoding `I_{C,D}`; arXiv:2605.16195v1, p. 21), **corrected: the gate
count carries an additive `log(M+R)` for the clock register**. There is a universal constant
`C₀` such that: let `a, b, c, d > 0`, `t > 0`, `M, R ≥ 1`, `h = t/M ≤ min{1/a, 1/b}`,
`ϵ'_be > 0`. There are `λ ≤ max{che², d/R}`, `K` with `2K ≤ C₀ ℓ(λ/ϵ'_be)/ℓ(ℓ(λ/ϵ'_be))` and a
circuit on `n + ⌈log₂(M+R)⌉ + a_{IC,D}` qubits, `a_{IC,D} = (2K+1) nanc + 2⌈log₂ K⌉ + 1`, using
`K` queries to `U_A` (as `U_A†`), `K` to `U_B`, one to `U_C`, one to `U_D` and
`O(K² log(λ/ϵ'_be) + log(M+R)) ⊆ O(log³(λ/ϵ'_be) + log(M+R))` additional gates, which for all
block-encodings `U_A, U_B, U_C, U_D` of `A/a, B/b, C/c, D/d` (`nanc` ancillas) is a
`(λ, a_{IC,D}, ϵ'_be)`-block-encoding of
`I_{C,D} = ∑_{m<M} |m⟩⟨m| ⊗ I_C + ∑_{m=M}^{M+R−1} |m⟩⟨m| ⊗ D/R` (Eq. (8)/(A80)). -/
theorem lemma_11 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n nanc : ℕ) (a b c d t : ℝ) (M R : ℕ) (ε : ℝ),
        0 < a → 0 < b → 0 < c → 0 < d → 0 < t → 1 ≤ M → 1 ≤ R →
        t / M * a ≤ 1 → t / M * b ≤ 1 → 0 < ε →
        ∃ (lam : ℝ) (K : ℕ), lam ≤ max (c * (t / M) * Real.exp 2) (d / R) ∧ 1 ≤ K ∧
          (2 * K : ℝ) ≤ C₀ * ell (lam / ε) / ell (ell (lam / ε)) ∧
          ∃ gs : List (Gate Orc (width n nanc)
              ((n + Nat.clog 2 (M + R)) + ((2 * K + 1) * nanc + 2 * Nat.clog 2 K + 1))),
            queries gs .A = K ∧ queries gs .B = K ∧ queries gs .C = 1 ∧ queries gs .D = 1 ∧
            queries gs .phi = 0 ∧ queries gs .psi = 0 ∧
            (gateCount gs : ℝ) ≤ C₀ * (K ^ 2 * ell (lam / ε) + ell (M + R)) ∧
            (gateCount gs : ℝ) ≤ C₀ * (ell (lam / ε) ^ 3 + ell (M + R)) ∧
            ∀ (A B C D : Op n) (O : ∀ j, Op (width n nanc j)),
              IsBlockEncoding (k := n) (a := nanc) a 0 (O .A) A →
              IsBlockEncoding (k := n) (a := nanc) b 0 (O .B) B →
              IsBlockEncoding (k := n) (a := nanc) c 0 (O .C) C →
              IsBlockEncoding (k := n) (a := nanc) d 0 (O .D) D →
              IsClockBlockEncoding lam ε (runMat O gs) (Ibig A B C D t M R) := by sorry

end MatDiffQ
