-- Prove2me | Theorems.hex_be.hex_d5.Thm_QRandSelfRed_theorem_2_4
-- name    : QRandSelfRed.theorem_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:26.853547+00:00
-- url     : https://prove2.me/theorems/bed5a2d9-32a4-57bc-bce4-b1547c41e548
-- title:
--   Theorem 2.4 (Error-less warm-up) — the warm-up outputs Mx w.p. ≥ 2/3 with Õ((q/ε)^{O(log 1/ε)}) oracle calls, O(n log 1/ε) entry queries, time Õ((q/ε)^{O(log 1/ε)} T)
-- statement:
--   There are universal constants $C_0,C_1$ (the warm-up's parameters $L=\lceil C_0\log_2(1/\varepsilon)\rceil$, $R=\lceil(C_1/\varepsilon^{2t+1})\log_2(Q+2)\rceil$) and $C$ such that for every finite field $\mathbb F$ ($q=|\mathbb F|$), $n$, $0<\varepsilon\le1/2$, $M$, error-less oracle $\mathcal O$ with agreement at least $\varepsilon$ (Definition 2.3) and $x$: the warm-up algorithm outputs $Mx$ with probability at least $2/3$ over its internal randomness; on every run it makes at most $C(q/\varepsilon)^{C\log_2(1/\varepsilon)}(\log_2(2+n+q+1/\varepsilon))^C$ calls to $\mathcal O$ and at most $C\,n\log_2(1/\varepsilon)$ entry queries to $M$; and if one call to $\mathcal O$ costs $T\ge n$ (with $T\ge1$), its running time is at most $C(q/\varepsilon)^{C\log_2(1/\varepsilon)}T(\log_2(2+n+q+1/\varepsilon))^C$.
--
--   Differences from the source:
--   - generalization: over 𝔽_2 with the factor (2/ε)^{O(log(1/ε))} → over every finite field 𝔽_q with (q/ε)^{O(log(1/ε))}; reason: Appendix A proves the 𝔽_q version (p. 34: "The proof works over any finite field"); at q = 2 it is the printed statement
--   - reading: "the warm-up algorithm" with "L = O(log(1/ε))" rounds and R = ⌈(C/ε^{2t+1}) log(Q + 2)⌉ "for a sufficiently large constant C" → the procedure `warmup` with t = ⌈log₂(1/ε)/2⌉ + 1, L = ⌈C₀ log₂(1/ε)⌉, Q = L(2(⌈log₂ n⌉ + 1) + 1), R = ⌈(C₁/ε^{2t+1}) log₂(Q + 2)⌉ for existential universal C₀, C₁; reason: Appendix A's parameter choices; "split into halves" and "return any candidate" fixed as first half and first candidate
--   - reading: running time / queries of a classical procedure → worst-case weighted count of the concrete CProg procedure in the unit-cost field-operation model (n operations per vector operation on 𝔽^n, one per sampled field element, T per oracle call, one per entry query); reason: the paper counts elementary (field) operations; the procedure is the one of the proof
--   - reading: resource bounds of the algorithm → bounds on every seed (worst case over the internal randomness); reason: the paper's algorithm has fixed worst-case bounds; this is at least as strong as an expected bound
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - reading: T ≥ n with T = 0 possible when n = 0 → time clause for T ≥ n and T ≥ 1; reason: at n = T = 0 the printed bound Õ(F·T) is 0 while every run performs at least K ≥ 1 operations (Correct scans its candidate list), so the clause is read for nonzero oracle cost; for n ≥ 1 the hypotheses coincide
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Theorem 2.4, p. 9

import Definitions.hex_ef.hex_5c.Def_QRandSelfRed_Warmup

namespace QRandSelfRed

open Matrix

/-- **Theorem 2.4 (Error-less warm-up)** (arXiv:2609.39823v1, Theorem 2.4, p. 9; proof in
Appendix A, pp. 34-35), over every finite field `𝔽_q` (the printed `(2/ε)` is the case `q = 2`
of `(q/ε)`). "Let `0 < ε ≤ 1/2`. Given an error-less oracle with agreement at least `ε`, the
warm-up algorithm outputs `Mx` for any given `x` with probability at least `2/3` over the
internal randomness. It makes `Õ((2/ε)^{O(log(1/ε))})` calls to `𝒪` and `O(n log(1/ε))` entry
queries to `M`. If one call to `𝒪` costs time `T ≥ n`, then the running time is
`Õ((2/ε)^{O(log(1/ε))} T)`."

The warm-up algorithm is `warmup` (Section 2.1 with Appendix A's parameters `t, L, Q, R`) for
universal constants `C₀, C₁`; `C` is the universal constant of the bounds. For every field, `n`,
`0 < ε ≤ 1/2`, `M`, error-less oracle `𝒪` with agreement `≥ ε` (Definition 2.3) and `x`: the
output is `Mx` with probability `≥ 2/3`; on every run the number of calls to `𝒪` is
`≤ C (q/ε)^{C log₂(1/ε)} polylog(n, q, 1/ε)`, the number of entry queries is
`≤ C n log₂(1/ε)`, and for every `T ≥ n` with `T ≥ 1` the running time (unit-cost field operations, `T` per
call to `𝒪`) is `≤ C (q/ε)^{C log₂(1/ε)} T polylog(n, q, 1/ε)`. -/
theorem theorem_2_4 :
    ∃ C₀ C₁ C : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ} (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
        ∀ (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → Option (Fin n → 𝔽)),
          ErrorLess M O ε → ∀ x : Fin n → 𝔽,
            (warmup errorlessCall C₀ C₁ ε x).prob O (fun _ _ => true) M
                (· = some (M *ᵥ x)) ≥ 2 / 3 ∧
            ((warmup errorlessCall C₀ C₁ ε x).cost O (fun _ _ => true) M 1 0 0 0 : ℝ) ≤
              C * qeFactor C (Fintype.card 𝔽) ε * polylog C ((n : ℝ) + Fintype.card 𝔽 + 1 / ε) ∧
            ((warmup errorlessCall C₀ C₁ ε x).cost O (fun _ _ => true) M 0 0 1 0 : ℝ) ≤
              C * n * Real.logb 2 (1 / ε) ∧
            ∀ T : ℕ, n ≤ T → 1 ≤ T →
              ((warmup errorlessCall C₀ C₁ ε x).cost O (fun _ _ => true) M T 0 1 1 : ℝ) ≤
                C * qeFactor C (Fintype.card 𝔽) ε * T *
                  polylog C ((n : ℝ) + Fintype.card 𝔽 + 1 / ε) := by sorry
