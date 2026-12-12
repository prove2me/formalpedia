-- Prove2me | Theorems.hex_93.hex_be.Thm_HiddenCodeSampling_theorem_6_2
-- name    : HiddenCodeSampling.theorem_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:05.337462+00:00
-- url     : https://prove2.me/theorems/93be5e96-92e3-5d70-98b8-34944d247fa8
-- title:
--   Theorem 6.2 — quantum easiness: honest Bob passes w.p. $1-o(1)$, classical Bob needs $\Omega(2^{n/2})$ queries
-- statement:
--   Fix $k\ge1$ logical qubits, and work in the Fourier-fishing oracle model with $n=k+m$ physical qubits, MeanTest on all checks of weight one and two, and PeakVerification at fraction $4/(3\cdot2^k)$.
--
--   1. **Cost of the honest prover.** Each honest sample is one run of the circuit that applies Hadamards to all qubits, makes one coherent query to the phase oracle $U_f$, applies Hadamards again and measures: exactly one oracle call and $2n+1$ gates.
--   2. **Quantum easiness.** There is $C_0$ such that for every $C\ge C_0$, with $\tau=1/n$ and $M=\lceil Cn^2\log n\rceil$, honest Bob (submitting $M$ independent samples of this circuit, $M$ coherent queries in total) passes both tests with probability $1-o(1)$ as $n\to\infty$, uniformly over Alice's private matrix $T_X$ and the decoder's tie rule:
--   $$
--   \Pr[\text{honest Bob passes}]\ \ge\ 1-\varepsilon\qquad\text{for all }n\ge n_0(\varepsilon).
--   $$
--   3. **Classical hardness.** For every $p_0>0$ there are $c>0$ and $n_0$ such that for every $n\ge n_0$, with $\tau=1/n$, every batch size $M\ge1$, every $T_X$, every maximum-likelihood decoder rule and every randomized classical prover making at most $q$ queries to the uniformly random $f$: if it passes with probability at least $p_0$, then
--   $$
--   q\ \ge\ c\,2^{n/2}.
--   $$
--
--   This is the paper's quantum–classical separation for passing both verification tests in the black-box model: coherent queries make the conditional peaks of the Fourier distribution accessible, while incoherent classical queries do not.
--
--   Differences from the source:
--   - encoding: $n$ physical qubits with $n>k$ → $n=k+m$ with $m\ge 1$; raw strings `Fin (k+m) → ZMod 2`, $T_X\in GL_{k+m}(\mathbb F_2)$, $\ell$ = first $k$ and $s$ = last $m$ bits of $T_Xx$; reason: the same instances: every $n>k$ is $k+m$ with $m\ge1$, and $C_X=T_X^{-1}(\mathbb F_2^k\times 0)$ is determined by $T_X$
--   - encoding: $f:\mathbb F_2^n\to\{+1,-1\}$ → $f$ valued in the unit group $\mathbb Z^\times=\{1,-1\}$; reason: the same functions
--   - encoding: the standard oracle $O_f$ with the answer qubit in $|-\rangle$, followed by an $X$-basis measurement → the phase oracle $U_f|v\rangle=f(v)|v\rangle$, and a Hadamard layer followed by a computational-basis measurement; reason: the paper states that $O_f$ with the answer qubit in $|-\rangle$ implements $U_f$ (p. 29); the measurement statistics are identical
--   - reading: honest Bob uses $M$ coherent queries and polynomial time → honest acceptance is defined from $M$ independent runs of an explicit circuit ($n$ Hadamards, one phase-oracle call, $n$ Hadamards, computational-basis measurement) and the statement records that this circuit makes exactly one oracle call and has $2n+1$ gates; reason: the paper's circuit (59)-(60) with its cost counted explicitly
--   - reading: $M=Cn^2\log n$ with a sufficiently large constant $C$ → $\exists C_0\ \forall C\ge C_0$, $M=\lceil C n^2\ln n\rceil$; reason: 'sufficiently large'; the ceiling makes $M$ an integer and the base of the logarithm only rescales $C$
--   - reading: honest Bob passes with probability $1-o(1)$ (as $n\to\infty$, $k$ fixed) → for every $\varepsilon>0$ there is $m_0$ such that for all $m\ge m_0$ and every private choice the acceptance probability is at least $1-\varepsilon$; reason: the definition of $o(1)$, uniform over the private choice as the proof's bounds are
--   - generalization: the decoder $D(s)=\arg\max_\ell p_f(T_X^{-1}(\ell,s))$ with a fixed tie rule → every decoder rule that picks a maximizer for every oracle and syndrome; reason: it holds for each tie rule, in particular the fixed one
--   - encoding: a classical prover with random coins making at most $q$ adaptive evaluation queries → a probability vector on a finite set of coin outcomes, each selecting a deterministic adaptive query tree that makes at most $q$ queries on every oracle; reason: with finitely many query points, answers and outputs every randomized algorithm induces a distribution on finitely many such trees; no time bound is imposed, as in the paper
--   - reading: classical Bob needs $\Omega(2^{n/2})$ queries to pass with constant probability → for every $p_0>0$ there are $c>0$ and $m_0$ such that for $m\ge m_0$, $\tau=1/n$, every batch size, private choice and $q$-query prover, $\Pr[\text{accept}]\ge p_0$ implies $q\ge c\,2^{n/2}$; reason: the definition of $\Omega$ for a fixed success probability
--   - generalization: the classical lower bound at $M=Cn^2\log n$ → the classical lower bound for every batch size $M\ge1$; reason: the soundness bound behind it is uniform in $M$; $M=\lceil Cn^2\ln n\rceil$ is one instance
--   - generalization: Alice's private $T_X$ (Bob does not know it) → the bound holds for every fixed invertible $T_X$, and the prover is quantified after $T_X$, so it may depend on it; reason: a prover that ignores $T_X$ is one instance
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.2, p. 30 (PDF 30), Theorem 6.2, Eq. (68); Appendix D.2.2, pp. 44-45

import Mathlib
import Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing

namespace HiddenCodeSampling

/-- **Theorem 6.2 (Quantum easiness)** (arXiv:2510.05262v2, p. 30). Fix `k ≥ 1` logical qubits; the
physical qubit number is `n = k + m`.

1. The honest circuit uses exactly one coherent oracle query and `2n + 1` gates per sample.
2. There is `C₀` such that for every `C ≥ C₀`, with `τ = 1/n` and `M = ⌈C n² log n⌉`, honest Bob
   (`M` independent runs of the honest circuit) passes MeanTest and PeakVerification with
   probability `1 − o(1)` as `n → ∞`, uniformly over Alice's private `T_X` and decoder tie rule.
3. For every `p₀ > 0` there are `c > 0` and `n₀` such that for `n ≥ n₀`, `τ = 1/n`, every batch size
   `M ≥ 1`, every `T_X`, every maximum-likelihood decoder rule and every randomized classical prover
   making at most `q` queries, passing with probability at least `p₀` forces `q ≥ c 2^{n/2}`. -/
theorem theorem_6_2 (k : ℕ) (hk : 1 ≤ k) :
    (∀ n : ℕ, oracleCalls (honestCircuit n) = 1 ∧ (honestCircuit n).length = 2 * n + 1) ∧
    (∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        1 - ε ≤ honestAcceptProb (sampleSize C (k + m)) (1 / ((k + m : ℕ) : ℝ)) T Dec) ∧
    (∀ p₀ : ℝ, 0 < p₀ → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : ℕ, 1 ≤ M →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
          p₀ ≤ classicalAcceptProb (1 / ((k + m : ℕ) : ℝ)) T Dec P →
          c * Real.sqrt ((2 : ℝ) ^ (k + m)) ≤ (q : ℝ)) := by sorry

end HiddenCodeSampling
