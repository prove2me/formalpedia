-- Prove2me | Theorems.hex_9a.hex_d7.Thm_QRandSelfRed_theorem_4_1
-- name    : QRandSelfRed.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:57.3519+00:00
-- url     : https://prove2.me/theorems/9ad79b59-c814-555a-8a78-20608a59b2b0
-- title:
--   Theorem 4.1 (Main result) — quantum ε-tolerant random self-reduction for x ↦ Mx with Õ((q/ε)^{O(log 1/ε)}√(n/b)) U_𝒪-queries
-- statement:
--   There is a universal constant $C>0$ such that for every $n$, every $0<\varepsilon\le1/2$, every $b,\kappa\in[n]$ and every finite field $\mathbb F$ of size $q$ there is a randomized quantum oracle algorithm $\mathcal R_{b,\kappa}$ (Section 3.4 model: circuits of one- and two-qubit gates with query gates for $U_M$ and $U_{\mathcal O}$, chosen before $M$ and $\mathcal O$) such that:
--
--   - for every $M\in\mathbb F^{n\times n}$ and every $\mathcal O:\mathbb F^n\to\mathbb F^n$ with $\Pr_z[\mathcal O(z)=Mz]\ge\varepsilon$, and every $x\in\mathbb F^n$, $\Pr[\mathcal R^{\mathcal O,M}_{b,\kappa}(x)=Mx]\ge2/3$ (over the seed and the measurements);
--   - on every input and seed, for every cost $T\ge n$ of one $U_{\mathcal O}$-query, with $F=(q/\varepsilon)^{C\log_2(1/\varepsilon)}$ and $\mathrm{pl}=(\log_2(2+n+q+1/\varepsilon))^C$: no $U_{\mathcal O}^\dagger$ is used; queries to $U_{\mathcal O}\le C\,F\sqrt{n/b}\,\mathrm{pl}$; queries to $U_M\le C(F\,n^{3/2}/\sqrt b+n\sqrt{b\kappa})\,\mathrm{pl}$; time $\le C(F\,T\sqrt{n/b}+\Psi(n,b,\kappa)\sqrt{n/b})\,\mathrm{pl}$; and time $\le C(F\,T\sqrt{n/b}+(n/\kappa)^{3/2}\sqrt{n/b}+n\sqrt{b\kappa})\,\mathrm{pl}$.
--
--   Differences from the source:
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - reading: a randomized *uniform* algorithm (a deterministic classical compiler outputs the circuit for each seed) → a family of randomized circuits for each choice of the public parameters (n, 𝔽, ε, b, κ, input x), chosen before M and 𝒪; computability of the compiler is not formalized; reason: the success and resource claims concern the circuits; quantifying them before the oracles keeps the oracle-independence the statement needs
--   - reading: resource bounds of the algorithm → bounds on every seed (worst case over the internal randomness); reason: the paper's algorithm has fixed worst-case bounds; this is at least as strong as an expected bound
--   - encoding: input oracles U_M and U_𝒪 only (no inverse access outside Appendix B) → circuits with nAdj = 0 (no use of the adjoint of the second slot); reason: the second slot also allows the adjoint, needed for Theorem B.1; requiring zero adjoint uses is exactly the Section 4 oracle set
--   - reading: ℛ_{b,κ} fixed for n, ε, b, κ, then 𝔽 of size q given → for every 𝔽 an algorithm (the field a public parameter), before M, 𝒪, x and T; reason: the statement's bounds depend on q; a uniform algorithm receives the field's description
--   - encoding: the output Mx and T elementary operations per U_𝒪 query → the output register holds the encoding of Mx; T a natural number; reason: a measured output and a cost count
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Theorem 4.1, p. 21

import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Theorem 4.1 (Main result)** (arXiv:2609.39823v1, Theorem 4.1, p. 21). "For every
`n ∈ ℕ`, a promise lower bound `ε`, and `b, κ ∈ [n]`, there is a randomized uniform quantum
algorithm `ℛ_{b,κ}` such that the following holds. Let `𝔽` be a finite field of size `q`, let
`0 < ε ≤ 1/2` and let `M ∈ 𝔽^{n×n}` and `𝒪 : 𝔽^n → 𝔽^n` satisfy `Pr_{z∈𝔽^n}[𝒪(z) = Mz] ≥ ε`.
Then, for every `x ∈ 𝔽^n`, `Pr[ℛ^{𝒪,M}_{b,κ}(x) = Mx] ≥ 2/3`. The probability is over the
internal randomness and quantum measurements. If one `U_𝒪`-query costs `T ≥ n` elementary
operations, … then the bounds are queries to `U_𝒪`: `Õ((q/ε)^{O(log(1/ε))} √(n/b))`; queries to
`U_M`: `Õ((q/ε)^{O(log(1/ε))} n^{3/2}/√b + n√(bκ))`; time:
`Õ((q/ε)^{O(log(1/ε))} T √(n/b) + Ψ(n, b, κ) √(n/b))`. Using `T ≥ n`, the time bound may
equivalently be written as `Õ((q/ε)^{O(log(1/ε))} T √(n/b) + (n/κ)^{3/2} √(n/b) + n√(bκ))`."

One universal constant `C` (all `O`/`Õ` constants, the exponent constant, the polylog exponent)
is fixed first. For every `n`, `0 < ε ≤ 1/2`, `b, κ ∈ [n]` and finite field `𝔽` there is a
randomized quantum oracle algorithm in the model of Section 3.4 (`LinAlg`: circuits over
arbitrary one- and two-qubit gates with query gates for `U_M` and `U_𝒪`, the field a public
parameter, the input `x` compiled in, chosen before `M` and `𝒪`) such that for every `M`, every
deterministic `𝒪` with agreement `≥ ε` and every `x`, `Pr[output = Mx] ≥ 2/3`; and on every
input and seed, for every `T ≥ n`, the circuit uses no `U_𝒪†` and satisfies the three resource
bounds, with both forms of the time bound (`Thm41Bounds`). -/
theorem theorem_4_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (ε : ℝ) (b κ : ℕ), 0 < ε → ε ≤ 1 / 2 → 1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n →
        ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽],
          ∃ A : LinAlg 𝔽 n,
            (∀ (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)),
              agreement M O ≥ ε → ∀ x : Fin n → 𝔽, A.successProb M O x ≥ 2 / 3) ∧
            ∀ (x : Fin n → 𝔽) (σ : Fin ((A.alg x).S + 1)) (T : ℕ), n ≤ T →
              ((A.alg x).circ σ).nAdj = 0 ∧
              Thm41Bounds C n (Fintype.card 𝔽) b κ T ε ((A.alg x).circ σ).nO
                ((A.alg x).circ σ).nM (((A.alg x).circ σ).time T) := by sorry
