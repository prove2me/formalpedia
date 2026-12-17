-- Prove2me | Theorems.hex_7b.hex_29.Thm_FrictionAuction_proposition_B_1
-- name    : FrictionAuction.proposition_B_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:46.918198+00:00
-- url     : https://prove2.me/theorems/7b2978b4-ea00-53c8-b040-0c5d5b5d6871
-- title:
--   Proposition B.1 — exchange and saturation capacities as a maximum over the base polyhedron
-- statement:
--   Let $E$ be a finite set and $\rho:2^E\to\mathbb Z$ submodular with $\rho(\emptyset)=0$. For $x\in P(\rho)$, $e\in E$ and $f\in(E\setminus\{e\})\cup\{0\}$, the capacity $c(x,e,f)=\max\{\alpha\in\mathbb Z_+:x+\alpha(\chi_e-\chi_f)\in P(\rho)\}$ exists and
--   $c(x,e,f)=\max\{y(e):y\in B(\rho),\ y|_{E\setminus\{f\}}\ge x|_{E\setminus\{f\}}\}-x(e)$, the maximum on the right being attained.
--
--   Differences from the source:
--   - encoding: f ∈ (E ∖ {e}) ∪ {0} with χ_0 = 0 → f : Option E with f ≠ some e, none playing 0 and optChi none = 0; reason: Lean convention for adjoining the symbol 0
--   - encoding: c(x, e, f) = max{…} − x(e) → ∃ c, c is the greatest element of {α ≥ 0 : x + α(χ_e − χ_f) ∈ P(ρ)} and c + x(e) the greatest element of {y(e) : y ∈ B(ρ), y ≥ x off f}; reason: the paper's maxima are asserted to be attained, with the identity between them
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition B.1, p. 32

import Mathlib
import Definitions.hex_f1.hex_89.Def_FrictionAuction_SubmodularPolyhedron

namespace FrictionAuction

/-- **Proposition B.1** (Oki and Sato, arXiv:2604.10563v3, Proposition B.1, p. 32). Let `E` be a
finite ground set and `ρ : 2^E → ℤ` submodular with `ρ(∅) = 0`. For `x ∈ P(ρ)`, `e ∈ E` and
`f ∈ (E ∖ {e}) ∪ {0}`,
`c(x, e, f) = max{y(e) : y ∈ B(ρ), y|_{E∖{f}} ≥ x|_{E∖{f}}} − x(e)`,
where `c(x, e, f) = max{α ∈ ℤ_+ : x + α(χ_e − χ_f) ∈ P(ρ)}`.

**Formalization Note.** Both maxima are asserted to exist (`IsGreatest`) and to satisfy the
identity. `f` is an `Option E` (`none` is the paper's `0`, `χ_0 = 0`), and `f ≠ some e`. -/
theorem proposition_B_1 {E : Type} [Fintype E] [DecidableEq E] (ρ : Finset E → ℤ)
    (hsub : IsSubmodular ρ) (hempty : ρ ∅ = 0) (x : E → ℤ) (hx : x ∈ subPoly ρ) (e : E)
    (f : Option E) (hf : f ≠ some e) :
    ∃ c : ℤ,
      IsGreatest {α : ℤ | 0 ≤ α ∧
          (fun k => x k + α * (DiscreteConvex.MConvexFunctions.CharVec e k - optChi f k)) ∈
            subPoly ρ} c ∧
        IsGreatest {r : ℤ | ∃ y ∈ subBase ρ, (∀ k : E, f ≠ some k → x k ≤ y k) ∧ r = y e}
          (c + x e) := by sorry

end FrictionAuction
