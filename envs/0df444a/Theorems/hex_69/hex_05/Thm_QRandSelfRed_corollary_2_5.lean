-- Prove2me | Theorems.hex_69.hex_05.Thm_QRandSelfRed_corollary_2_5
-- name    : QRandSelfRed.corollary_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:23.032692+00:00
-- url     : https://prove2.me/theorems/6905534c-72e3-533f-9481-d6528a1abfad
-- title:
--   Corollary 2.5 — warm-up with a perfect verifier in time Õ((q/ε)^{O(log 1/ε)}(T + S)), and a quantum reduction in time Õ((q/ε)^{O(log 1/ε)}(T + n^{3/2}))
-- statement:
--   There are universal constants $C_0,C_1$ (the warm-up's parameters) and $C$ such that for every finite field $\mathbb F$ ($q=|\mathbb F|$), $n$ and $0<\varepsilon\le1/2$:
--
--   1. for every $M$, every $\mathcal O:\mathbb F^n\to\mathbb F^n$ with $\Pr_z[\mathcal O(z)=Mz]\ge\varepsilon$ and every $x$, the warm-up run with the error-less oracle $\mathcal O_\bot$ (one call to $\mathcal O$, then the perfect verifier $\mathcal V_M(z,y)=[y=Mz]$) outputs $Mx$ with probability $\ge2/3$, and for every $T\ge n$ with $T\ge1$ and every $S$, with cost $T$ per call to $\mathcal O$ and $S$ per call to $\mathcal V_M$, its worst-case running time is at most $C\,(q/\varepsilon)^{C\log_2(1/\varepsilon)}(T+S)(\log_2(2+n+q+1/\varepsilon))^C$;
--   2. there is a randomized quantum oracle algorithm (model of Section 3.4, fixed before $M$ and $\mathcal O$, no $U_{\mathcal O}^\dagger$) that for every $M$, every deterministic $\mathcal O$ with agreement $\ge\varepsilon$ and every $x$ outputs $Mx$ with probability $\ge2/3$, and on every seed runs, for every $T\ge n$, in time at most $C\,(q/\varepsilon)^{C\log_2(1/\varepsilon)}(T+n^{3/2})(\log_2(2+n+q+1/\varepsilon))^C$.
--
--   Differences from the source:
--   - generalization: over 𝔽_2 with the factor (2/ε)^{O(log(1/ε))} → over every finite field 𝔽_q with (q/ε)^{O(log(1/ε))}; reason: Appendix A proves the 𝔽_q version (p. 34: "The proof works over any finite field"); at q = 2 it is the printed statement
--   - reading: running time / queries of a classical procedure → worst-case weighted count of the concrete CProg procedure in the unit-cost field-operation model (n operations per vector operation on 𝔽^n, one per sampled field element, T per oracle call, one per entry query); reason: the paper counts elementary (field) operations; the procedure is the one of the proof
--   - reading: "the warm-up gives a reduction" with a perfect verifier → the warm-up of Section 2.1 with Appendix A's parameters (universal C₀, C₁) run on 𝒪_⊥ (one call to 𝒪, then the verifier; proof p. 35), the verifier a primitive answering [y = Mz] at cost S; reason: the proof's construction; a perfect verifier decides exactly whether y = Mz
--   - reading: "Using the quantum matrix-vector verifier of [AGG+24], gives running time Õ(…(T + n^{3/2}))" → existence of a quantum oracle algorithm with that running time and success ≥ 2/3; reason: the [AGG+24] verifier is the proof route, not part of the claim
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - reading: a randomized *uniform* algorithm (a deterministic classical compiler outputs the circuit for each seed) → a family of randomized circuits for each choice of the public parameters (n, 𝔽, ε, b, κ, input x), chosen before M and 𝒪; computability of the compiler is not formalized; reason: the success and resource claims concern the circuits; quantifying them before the oracles keeps the oracle-independence the statement needs
--   - reading: resource bounds of the algorithm → bounds on every seed (worst case over the internal randomness); reason: the paper's algorithm has fixed worst-case bounds; this is at least as strong as an expected bound
--   - encoding: input oracles U_M and U_𝒪 only (no inverse access outside Appendix B) → circuits with nAdj = 0 (no use of the adjoint of the second slot); reason: the second slot also allows the adjoint, needed for Theorem B.1; requiring zero adjoint uses is exactly the Section 4 oracle set
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - reading: T ≥ n with T = 0 possible when n = 0 → time clause for T ≥ n and T ≥ 1; reason: at n = T = 0 the printed bound Õ(F·T) is 0 while every run performs at least K ≥ 1 operations (Correct scans its candidate list), so the clause is read for nonzero oracle cost; for n ≥ 1 the hypotheses coincide
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Corollary 2.5, p. 9

import Definitions.hex_ef.hex_5c.Def_QRandSelfRed_Warmup
import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Corollary 2.5 (Correction with a verifier)** (arXiv:2609.39823v1, Corollary 2.5, p. 9;
proof in Appendix A, p. 35), over every finite field `𝔽_q` (the printed `(2/ε)` is the case
`q = 2` of `(q/ε)`). "Suppose `𝒪` has agreement at least `ε`, and a perfect verifier `𝒱_M`
decides whether a proposed answer is correct. If one call to `𝒪` costs time `T ≥ n` and one call
to `𝒱_M` costs time `S`, then the warm-up gives a reduction with running time
`Õ((2/ε)^{O(log(1/ε))}(T + S))`. Using the quantum matrix-vector verifier of [AGG+24], gives
running time `Õ((2/ε)^{O(log(1/ε))}(T + n^{3/2}))`."

There are universal constants `C₀, C₁` (the warm-up's parameters) and `C` such that, for every
field, `n` and `0 < ε ≤ 1/2`:
1. the warm-up run with the error-less oracle `𝒪_⊥` (one call to `𝒪`, then the perfect
   verifier `𝒱_M(z, y) = [y = Mz]`), for every `M`, every `𝒪 : 𝔽^n → 𝔽^n` with agreement `≥ ε`
   and every `x`, outputs `Mx` with probability `≥ 2/3` and runs, for all `T ≥ n` with `T ≥ 1` and all `S`, in
   worst-case time `≤ C (q/ε)^{C log₂(1/ε)} (T + S) polylog(n, q, 1/ε)`;
2. there is a randomized quantum oracle algorithm (Section 3.4 model, fixed before `M` and `𝒪`)
   that for every `M`, every deterministic `𝒪` with agreement `≥ ε` and every `x` outputs `Mx`
   with probability `≥ 2/3`, makes no `U_𝒪†` query, and on every seed runs in time
   `≤ C (q/ε)^{C log₂(1/ε)} (T + n^{3/2}) polylog(n, q, 1/ε)` for every `T ≥ n`. -/
theorem corollary_2_5 :
    ∃ C₀ C₁ C : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C ∧
      (∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ} (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
        ∀ (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)), agreement M O ≥ ε →
          ∀ x : Fin n → 𝔽,
            (warmup verifiedCall C₀ C₁ ε x).prob O (perfectVerifier M) M
                (· = some (M *ᵥ x)) ≥ 2 / 3 ∧
            ∀ T S : ℕ, n ≤ T → 1 ≤ T →
              ((warmup verifiedCall C₀ C₁ ε x).cost O (perfectVerifier M) M T S 1 1 : ℝ) ≤
                C * qeFactor C (Fintype.card 𝔽) ε * ((T : ℝ) + S) *
                  polylog C ((n : ℝ) + Fintype.card 𝔽 + 1 / ε)) ∧
      (∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
        ∃ A : LinAlg 𝔽 n,
          (∀ (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)),
            agreement M O ≥ ε → ∀ x : Fin n → 𝔽, A.successProb M O x ≥ 2 / 3) ∧
          ∀ (x : Fin n → 𝔽) (σ : Fin ((A.alg x).S + 1)) (T : ℕ), n ≤ T →
            ((A.alg x).circ σ).nAdj = 0 ∧
            ((((A.alg x).circ σ).time T : ℕ) : ℝ) ≤
              C * qeFactor C (Fintype.card 𝔽) ε * ((T : ℝ) + (n : ℝ) ^ ((3 : ℝ) / 2)) *
                polylog C ((n : ℝ) + Fintype.card 𝔽 + 1 / ε)) := by sorry
