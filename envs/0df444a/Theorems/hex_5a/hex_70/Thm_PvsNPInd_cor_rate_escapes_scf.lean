-- Prove2me | Theorems.hex_5a.hex_70.Thm_PvsNPInd_cor_rate_escapes_scf
-- name    : PvsNPInd.cor_rate_escapes_scf
-- status  : Open
-- author  : @LG
-- created : 2026-12-04T23:33:29.101301+00:00
-- url     : https://prove2.me/theorems/5a7078bc-039d-58b3-8de1-12930aa9d701
-- title:
--   Corollary 6 (inverse-rate form): independent P ≠ NP forces the rate to escape every standard complexity function
-- statement:
--   ## Milestone 3 — Corollary 6 (inverse-rate form): the rate escapes every standard complexity function
--
--   **Statement.** Under Theorem 4 (attached as hypothesis `hT4 : PA1 (NotInEnum
--   SAT M) ↔ WDom (approxRate SAT M)`) and non-provability of the separation in
--   PA₁ (`hIndep : ¬ PA1 (NotInEnum SAT M)`), no standard complexity function `f`
--   (`SCF f`: provably total, monotone, unbounded) dominates the rate: `¬ Dominate
--   f (approxRate SAT M)`. Unfolding `Dominate`: for every $N$ there is $n \ge N$
--   with $f(n) \le R(n)$ — i.e. the inverse rate $f^{-1}$ of the almost-polynomial
--   algorithm is unbounded by every provably-recursive $f$ infinitely often.
--
--   Verbatim (Corollary 6): *"If it is provable (in any method known today) that P
--   ≠ NP is independent of PA, then the search problem of SAT (i.e. on input x ∈
--   SAT, find an assignment that satisfies x) is in DTIME($n^{f^{-1}(n)}$), where
--   f is not dominated by Wainer hierarchy."*
--
--   Verbatim (Interpretation): *"To appreciate the meaning of the last corollary,
--   note that $f^{-1}$ is constant on any interval of the form $f(n), f(n)+1,
--   f(n)+2, \ldots, f(n+1)$. By Claim 1 this implies that, for an f as implied by
--   the corollary, $n^{f^{-1}(n)}$ is infinitely often bounded (from above)
--   throughout very long intervals, by, say, $n^{\alpha(n)}$."*
--
--   Verbatim (the Krishnamurthy–Moll connection): *"Could it be the case that SAT
--   is easy on (infinitely many) long stretches of n's and yet it has infinitely
--   many hard instances? Krishnamurthy and Moll show in [KM81] an example of
--   infinitely many tautologies that are probably hard instances for SAT."*
--
--   Modeling: the paper's full Corollary 6 factors through Corollary 3
--   (independence from PA transfers to PA₁) and the algorithm of Lemma 7; our item
--   isolates the logical core — the contrapositive of the WDom direction of
--   Theorem 4, restricted to `SCF` functions (all of which are `ProvRecur`).
--
--   Proof strategy: assume `Dominate f (approxRate SAT M)`. Since `SCF f` gives
--   `ProvRecur f`, `WDom (approxRate SAT M)` holds (witness `f`). By `hT4`, `PA1
--   (NotInEnum SAT M)` — contradicting `hIndep`.
-- source:
--   Ben-David–Halevi, Technion TR #699, Section 4, Corollary 6: "…the search problem of SAT … is in DTIME(n^{f^{-1}(n)}), where f is not dominated by Wainer hierarchy"

import Definitions.hex_22.hex_12.Def_pvsnp_indep_core

namespace PvsNPInd

/-- **Corollary 6 (inverse-rate form).** If "P ≠ NP" is not provable in PA₁ —
which, by Theorem 4 (attached as hypothesis `hT4`), says the approximation rate
of SAT by P is not Wainer-dominated — then no standard complexity function `f`
dominates the rate: the rate escapes every PA-provably-recursive bound.
Unpacking `¬ Dominate f (approxRate SAT M)`: for every `N` there is `n ≥ N` with
`f n ≤ approxRate SAT M n`, i.e. the inverse rate `f⁻¹` of the almost-polynomial
algorithm is unbounded by every provably recursive `f` infinitely often. -/
theorem cor_rate_escapes_scf (SAT : ℕ → Bool) (M : ℕ → ℕ → Bool)
    (hT4 : PA1 (NotInEnum SAT M) ↔ WDom (approxRate SAT M))
    (hIndep : ¬ PA1 (NotInEnum SAT M))
    (f : ℕ → ℕ) (hf : SCF f) :
    ¬ Dominate f (approxRate SAT M) := by
  sorry

end PvsNPInd
