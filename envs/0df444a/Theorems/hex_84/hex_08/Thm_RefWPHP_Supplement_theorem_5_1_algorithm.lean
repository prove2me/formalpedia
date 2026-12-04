-- Prove2me | Theorems.hex_84.hex_08.Thm_RefWPHP_Supplement_theorem_5_1_algorithm
-- name    : RefWPHP.Supplement.theorem_5_1_algorithm
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-03T12:09:44.683833+00:00
-- url     : https://prove2.me/theorems/8408dc1e-a11c-50c4-8365-603d3d1f5008
-- title:
--   The algorithm behind Theorem 5.1 (from automatability to CNF-SAT)
-- statement:
--   The algorithmic part of the proof of Theorem 5.1 (p. 39) of "Resolution Lower Bounds versus the Weak Pigeonhole Principle", with the two proof-complexity facts it uses taken as hypotheses.
--
--   **Statement.** Fix a depth $d$ and suppose that
--
--   1. $\mathrm{PK}_d$ is automatable in polynomial time on CNF formulas (a deterministic machine finds a $\mathrm{PK}_d$ refutation of every unsatisfiable CNF $\varphi$ within time polynomial in $|\varphi|$ plus the size of the smallest $\mathrm{PK}_d$ refutation);
--   2. (upper bound, satisfiable case) there is a constant $C$ such that for every satisfiable CNF $\varphi$ with $n$ variables and $m$ clauses and every $s$, the formula $\mathrm{Ref}_s(\varphi)$ has a $\mathrm{PK}_d$ refutation of size at most $(n+m+s+2)^C$;
--   3. (lower bound, unsatisfiable case) for every $\varepsilon\in(0,1]$ and every $k$, there is $n_0$ such that for every unsatisfiable CNF $\varphi$ with $n\ge n_0$ variables and $m\le 3^n$ clauses, every $\mathrm{PK}_d$ refutation of $\mathrm{Ref}_s(\varphi)$ with $s=\lfloor 2^{\varepsilon n}\rfloor$ has size greater than $s^k$.
--
--   Then CNF-SAT has a deterministic algorithm running in time $2^{o(n)}\cdot(n+m)^{O(1)}$.
--
--   Machines are Mathlib's multi-stack Turing machines (`Turing.FinTM2`), with the encodings used by the published definitions of automatability and of subexponential CNF-SAT.
--
--   In the paper, hypothesis 2 is Pudlák's upper bound and hypothesis 3 is Theorem 4.4, which assumes the Weak Pigeonhole Principle hypothesis. What remains here is the algorithm itself: run the automating machine on $\mathrm{Ref}_s(\varphi)$ for $s\approx 2^{n/j}$ with a time budget, recover soundness for small $n$ by self-reducibility, and dovetail over $j$.
-- source:
--   N. Arteche, Resolution Lower Bounds versus the Weak Pigeonhole Principle, STOC 2027 submission 1153 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1153.pdf), p. 39, proof of Theorem 5.1, the algorithm.

import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_8d.hex_c7.Def_RefWPHP_Supplement_PKAutomatable
import Definitions.hex_b7.hex_8f.Def_RefWPHP_Supplement_CNFSATSubexp

namespace RefWPHP

namespace Supplement

theorem theorem_5_1_algorithm (d : ℕ) (hA : PKAutomatable d)
    (hUpper : ∃ C : ℕ, ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)), ¬ Unsat φ →
      ∀ s : ℕ, ∃ ρ : List (Cedent (RefVar n m s)),
        IsPKRefutation d (refCNF φ s) ρ ∧ derivSize ρ ≤ (n + m + s + 2) ^ C)
    (hLower : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℕ, ∃ n₀ : ℕ,
      ∀ {n m : ℕ} (φ : Fin m → Finset (Lit n)), n₀ ≤ n → m ≤ 3 ^ n → Unsat φ →
        ∀ ρ : List (Cedent (RefVar n m ⌊(2 : ℝ) ^ (ε * n)⌋₊)),
          IsPKRefutation d (refCNF φ ⌊(2 : ℝ) ^ (ε * n)⌋₊) ρ →
            ⌊(2 : ℝ) ^ (ε * n)⌋₊ ^ k < derivSize ρ) :
    CNFSATSubexp := by sorry

end Supplement

end RefWPHP
