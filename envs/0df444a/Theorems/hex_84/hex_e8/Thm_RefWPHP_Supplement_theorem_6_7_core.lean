-- Prove2me | Theorems.hex_84.hex_e8.Thm_RefWPHP_Supplement_theorem_6_7_core
-- name    : RefWPHP.Supplement.theorem_6_7_core
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-03T12:55:28.777294+00:00
-- url     : https://prove2.me/theorems/84e862d9-4b4c-5336-aa40-cb575e00660d
-- title:
--   Exponential-size Ref refutations from the weak pigeonhole principle (the core of Theorem 6.7)
-- statement:
--   The input to the proof of Theorem 6.7 of "Resolution Lower Bounds versus the Weak Pigeonhole Principle": Theorem 6.6 (p. 48), combined with the stretch amplification invoked on p. 49 so that the hypothesis concerns $\mathrm{PHP}^{k^2}_k$.
--
--   **Statement.** There are a family of unsatisfiable CNF formulas $\psi_N$ with $v(N)\ge 1$ variables and $m(N)$ clauses, both polynomially bounded in $N$, and a constant $\delta>0$ such that, with $s(N)=\lfloor 2^{\delta N}\rfloor$:
--
--   1. for all large $N$ the formula $\mathrm{Ref}_{s(N)}(\psi_N)$ is unsatisfiable (every assignment falsifies one of its clauses);
--   2. there is a constant $c$ such that for every depth $d$: if the formulas $\mathrm{PHP}^{k^2}_k$ have $\mathrm{PK}_d$ refutations of size at most $k^{e}$ for some fixed $e$ and all large $k$, then for all large $N$ the formula $\mathrm{Ref}_{s(N)}(\psi_N)$ has a $\mathrm{PK}_{d+c}$ refutation of size at most $2^{e' N}$ for some fixed $e'$.
--
--   **Differences from the paper's Theorem 6.6.** The paper states that $\psi_N$ has constant width and $O(N)$ variables, that the pigeonhole principle used is $\mathrm{PHP}^{\lceil k^c\rceil}_k$ with $1<c<2$, and that the depth is $d+1+1/2$. Here only polynomial bounds on the number of variables and clauses are asserted, the hypothesis is about $\mathrm{PHP}^{k^2}_k$ (the passage to the smaller stretch is the amplification step of Proposition 4.1), and the depth increase is some constant $c$ chosen before $d$. The size bound $\mathrm{poly}(s)\cdot T(\mathrm{poly}(s))$ with polynomial $T$ is written as $2^{e'N}$.
--
--   In the paper $\psi_N$ is the xorification of a graph pigeonhole principle over a bounded-degree bipartite expander; this statement asserts only that a suitable family exists.
-- source:
--   N. Arteche, Resolution Lower Bounds versus the Weak Pigeonhole Principle, STOC 2027 submission 1153 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1153.pdf), p. 48-49, Theorem 6.6 with stretch amplification, as used in the proof of Theorem 6.7.

import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_dd.hex_a6.Def_RefWPHP_phpCNF
import Definitions.hex_73.hex_da.Def_RefWPHP_Supplement_Unsat

namespace RefWPHP

namespace Supplement

theorem theorem_6_7_core :
    ∃ (v m : ℕ → ℕ) (ψ : (N : ℕ) → Fin (m N) → Finset (Lit (v N))) (δ : ℝ),
      0 < δ ∧ (∀ N, 0 < v N) ∧ (∀ N, Unsat (ψ N)) ∧
      (∃ a : ℕ, ∀ N, v N ≤ (N + 2) ^ a ∧ m N ≤ (N + 2) ^ a) ∧
      (∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ w : RefVar (v N) (m N) ⌊(2 : ℝ) ^ (δ * N)⌋₊ → Bool,
        ∃ Γ ∈ refCNF (ψ N) ⌊(2 : ℝ) ^ (δ * N)⌋₊, ∀ χ ∈ Γ, PKFormula.eval w χ = false) ∧
      ∃ c : ℕ, ∀ d : ℕ,
        (∃ e m₀ : ℕ, ∀ k ≥ m₀, ∃ ρ : List (Cedent (Fin (k ^ 2) × Fin k)),
          IsPKRefutation d (phpCNF (k ^ 2) k) ρ ∧ derivSize ρ ≤ k ^ e) →
        ∃ e N₀ : ℕ, ∀ N ≥ N₀,
          ∃ ρ : List (Cedent (RefVar (v N) (m N) ⌊(2 : ℝ) ^ (δ * N)⌋₊)),
            IsPKRefutation (d + c) (refCNF (ψ N) ⌊(2 : ℝ) ^ (δ * N)⌋₊) ρ ∧
              derivSize ρ ≤ 2 ^ (e * N) := by sorry

end Supplement

end RefWPHP
