-- Prove2me | Theorems.hex_a5.hex_72.Thm_AutobidInapprox_maxsat_csp_encoding
-- name    : AutobidInapprox.maxsat_csp_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:03:41.583834+00:00
-- url     : https://prove2.me/theorems/a572c139-dfda-59ad-b44e-8ebf1f5cf8da
-- title:
--   The Section 4 CSP class encompasses MaxSAT (binary alphabet)
-- statement:
--   Section 4 works with a class of CSPs: variables $z_1,\dots,z_d$ take labels from an alphabet $\Sigma$, written $z_{i,\sigma}\in\{0,1\}$ with $\sum_{\sigma}z_{i,\sigma}=1$. Each clause has the form $\bigvee_{(i,\sigma)\in C}z_{i,\sigma}$, and the objective is to maximize $\sum_{C\in\mathcal C}\bigvee_{(i,\sigma)\in C}z_{i,\sigma}$. The paper remarks that this class "clearly encompasses MaxSAT when the alphabet is binary".
--
--   Formally, let $\Sigma=\{\mathrm{false},\mathrm{true}\}$ and let $F$ be a CNF formula over variables $z_1,\dots,z_d$. Each clause is a finite set of literals $(i,b)$, read as "$z_i=b$".
--
--   1. For every truth assignment $a$, the labeling $z_{i,\sigma}=[a(i)=\sigma]$ satisfies the uniqueness constraint (exactly one label per variable). Its CSP objective
--   $$\sum_{C\in F}\ \bigvee_{(i,\sigma)\in C}z_{i,\sigma}$$
--   equals the number of clauses of $F$ satisfied by $a$.
--   2. Conversely, every $\boldsymbol z$ obeying the uniqueness constraint is induced in this way by a truth assignment.
--
--   Hence the CSP optimum equals the MaxSAT optimum of $F$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4, 'Maximum cover' paragraph (p. 19: 'This class of CSPs clearly encompasses MaxSAT when the alphabet is binary')

import Mathlib

namespace AutobidInapprox

/-- **The CSP class of Section 4 encompasses MaxSAT** (arXiv:2602.09110v1, p. 19: "This class of
CSPs clearly encompasses MaxSAT when the alphabet is binary"). A CNF clause over variables `Fin d`
is a finite set of literals `(i, b)`, read as "`zᵢ = b`". For every truth assignment `a`, the
CSP labeling `z_{i,σ} = [a i = σ]` with alphabet `Bool` satisfies the uniqueness constraint
`Σ_σ z_{i,σ} = 1`, and the CSP objective `Σ_C ⋁_{(i,σ) ∈ C} z_{i,σ}` equals the number of clauses
satisfied by `a`; conversely every `z` obeying the uniqueness constraint comes from an assignment. -/
theorem maxsat_csp_encoding {d : ℕ} (F : Finset (Finset (Fin d × Bool))) :
    (∀ a : Fin d → Bool,
      (∀ i, (Finset.univ.filter (fun σ : Bool => a i = σ)).card = 1) ∧
      (F.filter (fun C => ∃ l ∈ C, a l.1 = l.2)).card =
        (F.filter (fun C => ∃ i σ, (i, σ) ∈ C ∧ a i = σ)).card) ∧
    (∀ z : Fin d → Bool → Prop, (∀ i, ∃! σ, z i σ) →
      ∃ a : Fin d → Bool, ∀ i σ, z i σ ↔ a i = σ) := by sorry

end AutobidInapprox
