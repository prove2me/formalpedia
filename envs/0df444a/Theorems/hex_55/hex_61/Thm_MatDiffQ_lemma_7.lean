-- Prove2me | Theorems.hex_55.hex_61.Thm_MatDiffQ_lemma_7
-- name    : MatDiffQ.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:05.50995+00:00
-- url     : https://prove2.me/theorems/55611680-1983-5efe-b077-e43dc5cc90c8
-- title:
--   Lemma 7 — block-encoding of V_A with O(ta log(1/ϵ)) controlled queries (corrected: max{1, ta} in the gate count)
-- statement:
--   There is a universal $C_0$ such that for all $n,\mathrm{nanc}$, $a>0$, $t\ge0$, real $\xi_A$, $M,R\ge1$ and $\epsilon>0$ there is a circuit using (controlled) $U_A$ and its inverse which, for every $A$ with $\mathrm{lognorm}(A)\le\xi_A$ and every $(a,\mathrm{nanc},0)$-block-encoding $U_A$ of $A$, is a block-encoding $U_{V_A}$ of $V_A=\sum_{m<M}|m\rangle\langle m|\otimes e^{t\frac mM(A-\xi_A1)}+\sum_{m=M}^{M+R-1}|m\rangle\langle m|\otimes e^{t(A-\xi_A1)}$ with $\|(\langle0|\otimes1)U_{V_A}(|0\rangle\otimes1)-V_A\|\le\epsilon$ (on the clock values $<M+R$), using at most $C_0\max\{1,ta\,\ell(1/\epsilon)\}$ queries and at most $C_0\big(\max\{1,ta\}\ell(1/\epsilon)(\mathrm{nanc}+\ell(ta+\ell(1/\epsilon))+\ell((M+R)/\epsilon))+\ell(1/\epsilon)^{5/2}\ell(ta+\ell(1/\epsilon))\big)$ additional gates.
--
--   Differences from the source:
--   - correction: ta log(1/ϵ) × (…) in the gate count → max{1, ta} ℓ(1/ϵ) × (…); reason: P3: with A = 0, ξ_A = 10/t, M = 1, R = 2ᵏ − 1, V_A ≈ |0⟩⟨0|_clock ⊗ 1 separates clock value 0 from the others on all k clock qubits, which needs Ω(k) gates, while the printed bound tends to a constant as t → 0 (DISPROOF.md)
--   - generalization: M = ⌈tµ⌉ (Lemma 7's context) and the term log((ta+R)/ϵ) → every M ≥ 1, with ℓ((M+R)/ϵ); reason: the proof's own count for U_frac is O(log((M+R)/ϵ)); for M = ⌈ta⌉ the two terms agree up to a factor 2
--   - reading: (a, a, 0)-block-encoding; the additive 'a' in (A46) → normalization a, nanc ancilla qubits; the additive term is nanc; reason: R8: the paper's 'a' is overloaded
--   - encoding: ‖(⟨0|⊗1)U_{V_A}(⟨0|⊗1) − V_A‖ ≤ ϵ → ‖(⟨0|⊗1)U_{V_A}(|0⟩⊗1) − V_A‖ ≤ ϵ; reason: typo: the bra on the right is a ket (as in Lemma 18)
--   - reading: O(ta log(1/ϵ) (queries)) → C₀ · max{1, ta log(1/ϵ) (queries)}; reason: R13: O-notation is about large values; one query is unavoidable when the bound falls below 1
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 7, p. 16

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 7** (Block-encoding of controlled time evolution operator (time-independent);
arXiv:2605.16195v1, p. 16). There is a universal constant `C₀` such that: for `a > 0`,
`t ≥ 0`, a known `ξ_A`, `M, R ≥ 1` and `ϵ > 0` there is a circuit using controlled-`U_A` and its
inverse that, for every `A` with `log-norm(A) ≤ ξ_A` and every `(a, nanc, 0)`-block-encoding
`U_A` of `A`, is a block-encoding `U_{V_A}` of
`V_A = ∑_{m<M} |m⟩⟨m| ⊗ e^{t(m/M)(A−ξ_A 1)} + ∑_{m=M}^{M+R−1} |m⟩⟨m| ⊗ e^{t(A−ξ_A 1)}` (A40)
with `‖(⟨0| ⊗ 1) U_{V_A} (|0⟩ ⊗ 1) − V_A‖ ≤ ϵ`, using `O(ta log(1/ϵ))` queries and
`O(ta log(1/ϵ)(nanc + log(ta + log(1/ϵ)) + log((M+R)/ϵ)) + log^{5/2}(1/ϵ) log(ta + log(1/ϵ)))`
additional primitive gates (`log = ℓ`; `ta` read as `max{1, ta}` where it multiplies a bound). -/
theorem lemma_7 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n nanc : ℕ) (a t ξ : ℝ) (M R : ℕ) (ε : ℝ),
        0 < a → 0 ≤ t → 1 ≤ M → 1 ≤ R → 0 < ε →
        ∃ (aV : ℕ) (gs : List (Gate Unit (fun _ => n + nanc) ((n + Nat.clog 2 (M + R)) + aV))),
          (queries gs () : ℝ) ≤ C₀ * max 1 (t * a * ell (1 / ε)) ∧
          (gateCount gs : ℝ) ≤
            C₀ * (max 1 (t * a) * ell (1 / ε) *
                (nanc + ell (t * a + ell (1 / ε)) + ell ((M + R) / ε)) +
              ell (1 / ε) ^ ((5 : ℝ) / 2) * ell (t * a + ell (1 / ε))) ∧
          ∀ (A : Op n) (U : Op (n + nanc)), IsBlockEncoding a 0 U A → LogNormLE A ξ →
            IsClockBlockEncoding 1 ε (runMat (fun _ => U) gs) (VAmat A ξ t M R) := by sorry

end MatDiffQ
