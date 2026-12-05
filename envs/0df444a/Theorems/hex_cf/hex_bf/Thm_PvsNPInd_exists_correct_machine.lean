-- Prove2me | Theorems.hex_cf.hex_bf.Thm_PvsNPInd_exists_correct_machine
-- name    : PvsNPInd.exists_correct_machine
-- status  : Open
-- author  : @LG
-- created : 2026-12-04T23:33:19.374779+00:00
-- url     : https://prove2.me/theorems/cfbf53a2-b486-5fbf-8b2f-9fb3f6e0da04
-- title:
--   Lemma 7 (combinatorial core): bounded inverse rate ⟹ a correct machine among the first $g(n)+1$
-- statement:
--   ## Milestone 2 — Lemma 7 (combinatorial core): bounded inverse rate ⟹ a short list always contains a correct machine
--
--   **Statement.** If `g` bounds the inverse approximation rate —
--   `∀ n, invRate (approxRate L M) n ≤ g n`, i.e. $g(n) \ge \max\{i : R(i) \le
--   n\}$ — then for every length $n$ some machine among the first $g(n)+1$
--   machines of the enumeration is correct on *all* inputs of length $\le n$:
--   `∃ j ≤ g n + 1, ∀ x ≤ n, M j x = L x`.
--
--   Verbatim (Section 3.2): *"Let us denote the approximation rate of SAT by P
--   ($R^{\mathrm{SAT}}_{\mathrm{P}}$) by R. If R⁻¹ is bounded by some easly [sic]
--   computed function g, then SAT is in DTIME($n^{1+\log g(n)} \times g(n)$)."*
--
--   Verbatim (the algorithm): *"for i := 1 to g(|x|) do begin Compute Mᵢ; Use a
--   simulation of Mᵢ as a SAT-oracle to find a satisfying assignment for x; If you
--   find one — accept x. end reject x."*
--
--   Modeling: this is the engine of the almost-polynomial algorithm — try the
--   first $g(|x|)+1$ machines, accept the first satisfying assignment found. Our
--   item isolates the purely combinatorial core (the running-time analysis, which
--   needs the paper's `DESC(i)` / $n^{\log i}$ machine model, is out of scope).
--
--   Proof strategy: by definition of `invRate` as `sSup {i | f i ≤ n}` with $f =
--   \mathrm{approxRate}\ L\ M$ and the assumption `invRate … ≤ g n`, the index
--   $g n + 1$ is *not* in $\{i : R(i) \le n\}$ (else `sSup` would be $\ge g n +
--   1$). Unfolding `approxRate`, $R(g n + 1) > n$ means: not every machine in the
--   prefix $j \le g n + 1$ fails on some input $\le n$; classically (`not_forall`)
--   some $j \le g n + 1$ fails on none, i.e. `∀ x ≤ n, M j x = L x`.
-- source:
--   Ben-David–Halevi, Technion TR #699, Section 3.2, Lemma 7: "If R⁻¹ is bounded by some easly computed function g, then SAT is in DTIME(n^{1+log g(n)} × g(n))"

import Definitions.hex_22.hex_12.Def_pvsnp_indep_core

namespace PvsNPInd

/-- **Lemma 7 (combinatorial core).** If `g` bounds the inverse approximation rate
(`invRate (approxRate L M) n ≤ g n` for every `n`), then for every length `n` some
machine among the first `g n + 1` machines of the canonical enumeration is correct
on all inputs of length at most `n`. This is the engine of the almost-polynomial
deterministic algorithm for SAT: try `M 0, …, M (g n)` and accept the first
satisfying assignment found. -/
theorem exists_correct_machine (L : ℕ → Bool) (M : ℕ → ℕ → Bool) (g : ℕ → ℕ)
    (hg : ∀ n, invRate (approxRate L M) n ≤ g n) (n : ℕ) :
    ∃ j ≤ g n + 1, ∀ x ≤ n, M j x = L x := by
  sorry

end PvsNPInd
