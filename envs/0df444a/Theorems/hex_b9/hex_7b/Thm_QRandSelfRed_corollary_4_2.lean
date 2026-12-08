-- Prove2me | Theorems.hex_b9.hex_7b.Thm_QRandSelfRed_corollary_4_2
-- name    : QRandSelfRed.corollary_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:14.182645+00:00
-- url     : https://prove2.me/theorems/b97b6c37-3f00-5bda-a99a-fa4666e1261b
-- title:
--   Corollary 4.2 — optimized parameters: time Õ((q/ε)^{O(log 1/ε)} nT^{1/3}) for n ≤ T ≤ n^{3/2}, Õ((q/ε)^{O(log 1/ε)} T) beyond, Õ((q/ε)^{O(log 1/ε)} n^{4/3}) at T = Θ(n)
-- statement:
--   There is one family of algorithms $\mathcal R_{b,\kappa}$ as in Theorem 4.1, one for each $n$, $0<\varepsilon\le1/2$, $b,\kappa\in[n]$ and finite field $\mathbb F$ ($q=|\mathbb F|$), fixed before $c$, $T$, $M$ and $\mathcal O$ (success $\ge2/3$ for every $M$, every $\mathcal O$ with agreement $\ge\varepsilon$ and every $x$; no $U_{\mathcal O}^\dagger$), such that for every $c\ge1$ there is $C>0$ for which all runs satisfy, for every $T\ge n$, with $F=(q/\varepsilon)^{C\log_2(1/\varepsilon)}$ and $\mathrm{pl}=(\log_2(2+n+q+1/\varepsilon))^C$:
--
--   (i) if $n\le T\le n^{3/2}$, $T^{4/3}/(cn)\le b\le cT^{4/3}/n$ and $n/(cT^{2/3})\le\kappa\le cn/T^{2/3}$: $U_{\mathcal O}$-queries $\le C\,F\,n/T^{2/3}\,\mathrm{pl}$, $U_M$-queries $\le C(F\,n^2/T^{2/3}+nT^{1/3})\,\mathrm{pl}$, time $\le C\,F\,nT^{1/3}\,\mathrm{pl}$;
--   (ii) in the setting of (i) or of (iii): $U_M$-queries $\le C\,F\,nT^{1/3}\,\mathrm{pl}$;
--   (iii) if $T>n^{3/2}$, $b=n$, $\kappa=1$: $U_{\mathcal O}$-queries $\le C\,F\,\mathrm{pl}$, $U_M$-queries $\le C(F\,n+n^{3/2})\,\mathrm{pl}$, time $\le C\,F\,T\,\mathrm{pl}$;
--   (iv) if $n\le T\le cn$ and $b,\kappa$ lie within the factor $c$ of $n^{1/3}$: time and $U_M$-queries $\le C\,F\,n^{4/3}\,\mathrm{pl}$.
--
--   Differences from the source:
--   - reading: choose b = Θ(T^{4/3}/n), κ = Θ(n/T^{2/3}); T = Θ(n), b = κ = Θ(n^{1/3}) → for every c ≥ 1 a constant C (depending on c only) such that the bounds hold for all b, κ ∈ [n] within the factor c of the displayed values, and n ≤ T ≤ cn; reason: at least as strong as any fixed choice of the Θ constants
--   - reading: "the displayed matrix-query bound is at most Õ(F nT^{1/3}) throughout the range T ≥ n" → the U_M bound Õ(F nT^{1/3}) for every T ≥ n with the corollary's choices: regime (i) for n ≤ T ≤ n^{3/2}, regime (iii) beyond; reason: b = Θ(T^{4/3}/n) leaves [n] when T > n^{3/2}; there the corollary chooses b = n, κ = 1
--   - reading: ℛ_{b,κ} as in Theorem 4.1 with b, κ chosen from T → one family of algorithms indexed by (n, ε, b, κ, 𝔽), fixed before c, T, M and 𝒪; each clause applies to the values of T for which (b, κ) is the clause's choice; reason: the algorithm of Theorem 4.1 depends on b, κ only and not on the Θ-factor c; at least as strong
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - reading: a randomized *uniform* algorithm (a deterministic classical compiler outputs the circuit for each seed) → a family of randomized circuits for each choice of the public parameters (n, 𝔽, ε, b, κ, input x), chosen before M and 𝒪; computability of the compiler is not formalized; reason: the success and resource claims concern the circuits; quantifying them before the oracles keeps the oracle-independence the statement needs
--   - reading: resource bounds of the algorithm → bounds on every seed (worst case over the internal randomness); reason: the paper's algorithm has fixed worst-case bounds; this is at least as strong as an expected bound
--   - encoding: input oracles U_M and U_𝒪 only (no inverse access outside Appendix B) → circuits with nAdj = 0 (no use of the adjoint of the second slot); reason: the second slot also allows the adjoint, needed for Theorem B.1; requiring zero adjoint uses is exactly the Section 4 oracle set
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Corollary 4.2, p. 21

import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Corollary 4.2** (arXiv:2609.39823v1, Corollary 4.2, p. 21). "Assume first that
`n ≤ T ≤ n^{3/2}`, and choose `b = Θ(T^{4/3}/n)` and `κ = Θ(n/T^{2/3})`. Then the bounds are
queries to `U_𝒪`: `Õ((q/ε)^{O(log(1/ε))} n/T^{2/3})`; queries to `U_M`:
`Õ((q/ε)^{O(log(1/ε))} n²/T^{2/3} + nT^{1/3})`; time: `Õ((q/ε)^{O(log(1/ε))} nT^{1/3})`. In
particular, the displayed matrix-query bound is at most `Õ((q/ε)^{O(log(1/ε))} nT^{1/3})`
throughout the range `T ≥ n`. If `T > n^{3/2}`, then choosing `b = n` and `κ = 1` gives queries to
`U_𝒪`: `Õ((q/ε)^{O(log(1/ε))})`; queries to `U_M`: `Õ((q/ε)^{O(log(1/ε))} n + n^{3/2})`; time:
`Õ((q/ε)^{O(log(1/ε))} T)`. In particular, when `T = Θ(n)`, choosing `b = κ = Θ(n^{1/3})` gives
running time and matrix-query complexity `Õ((q/ε)^{O(log(1/ε))} n^{4/3})`."

`Θ` is read as "within a factor `c`", for every `c ≥ 1`, the constant `C` depending only on
`c`. There is one family of algorithms `ℛ_{b,κ}` as in Theorem 4.1, indexed by the public
parameters `n, ε, b, κ` and the field and chosen before `c`, `T`, `M` and `𝒪` (success `≥ 2/3`
for every `M`, every `𝒪` with agreement `≥ ε` and every `x`; no `U_𝒪†`), such that for every
`c ≥ 1` there is `C` for which every run satisfies, for every `T ≥ n`, the four clauses of
`Cor42Bounds`: the three bounds of the regime `n ≤ T ≤ n^{3/2}` with `b, κ` in their
`Θ`-ranges; the matrix-query bound `Õ(F nT^{1/3})` in that regime and in the regime
`T > n^{3/2}`, `b = n`, `κ = 1`; the three bounds of the latter regime; and time and matrix
queries `Õ(F n^{4/3})` when `n ≤ T ≤ cn` and `b, κ` are within the factor `c` of `n^{1/3}`. -/
theorem corollary_4_2 :
    ∃ Alg : ∀ (n : ℕ) (_ε : ℝ) (_b _κ : ℕ) (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽],
        LinAlg 𝔽 n,
      (∀ (n : ℕ) (ε : ℝ) (b κ : ℕ), 0 < ε → ε ≤ 1 / 2 → 1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n →
        ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽],
          (∀ (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)),
            agreement M O ≥ ε → ∀ x : Fin n → 𝔽, (Alg n ε b κ 𝔽).successProb M O x ≥ 2 / 3) ∧
          ∀ (x : Fin n → 𝔽) (σ : Fin (((Alg n ε b κ 𝔽).alg x).S + 1)),
            (((Alg n ε b κ 𝔽).alg x).circ σ).nAdj = 0) ∧
      ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (ε : ℝ) (b κ : ℕ), 0 < ε → ε ≤ 1 / 2 → 1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n →
          ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
            (x : Fin n → 𝔽) (σ : Fin (((Alg n ε b κ 𝔽).alg x).S + 1)) (T : ℕ), n ≤ T →
            Cor42Bounds c C n (Fintype.card 𝔽) b κ T ε (((Alg n ε b κ 𝔽).alg x).circ σ).nO
              (((Alg n ε b κ 𝔽).alg x).circ σ).nM ((((Alg n ε b κ 𝔽).alg x).circ σ).time T)
              := by sorry

end QRandSelfRed
