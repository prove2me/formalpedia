-- Prove2me | Theorems.hex_c0.hex_98.Thm_ProductStateApprox_proposition_10
-- name    : ProductStateApprox.proposition_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:31.799476+00:00
-- url     : https://prove2.me/theorems/c0983866-b6f3-5c9d-8a83-b15686978a61
-- title:
--   Proposition 10 — for all $c,\alpha,\beta>0$ it is NP-hard to tell $\operatorname{unsat}(C)=0$ from $\operatorname{unsat}(C)\ge c|\Sigma|^\alpha/D^\beta$
-- statement:
--   For any constants $c,\alpha,\beta>0$ it is NP-hard to determine whether a 2-CSP $C$ with alphabet $\Sigma$ on a constraint graph of degree $D$ satisfies $\operatorname{unsat}(C)=0$ or $\operatorname{unsat}(C)\ge c|\Sigma|^\alpha/D^\beta$: the promise problem with YES = encodings of well-formed 2-CSPs of degree $D\ge1$ with $\operatorname{unsat}(C)=0$ and NO = those with $\operatorname{unsat}(C)\ge c|\Sigma|^\alpha/D^\beta$ is NP-hard under deterministic polynomial-time many-one reductions.
--
--   Differences from the source:
--   - reading: 'a constraint graph of degree D' → D-regular: every variable occurs in exactly D ≥ 1 constraints (repeated constraints allowed); reason: the strongest reading: NP-hardness on the regular instances implies it for any degree convention (average, maximum), since a promise problem with smaller YES and NO sets reduces to a larger one by the identity; the reduction of PDF 30-31 produces regular instances
--   - encoding: 'NP-hard to determine whether … or …' → PromiseNPHard: every L ∈ NP (PvsNP.NP) has a polynomial-time f (PvsNP.IsPolyTime) with L x → f x ∈ YES and ¬L x → f x ∈ NO, instances given by an explicit bitstring encoding; reason: the standard meaning of NP-hardness of a promise (gap) problem under Karp reductions; any reasonable encoding is polynomially equivalent
--   - encoding: 'a 2-CSP C with alphabet Σ' → variables Fin N, alphabet Fin s with s ≥ 1, a nonempty list of constraints on two distinct variables given by truth tables; reason: the instances on which unsat(C) is defined (footnote 2: each constraint involves 2 variables)
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Proposition 10, p. 9

import Mathlib
import Definitions.hex_bf.hex_e6.Def_ProductStateApprox_CSP

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Proposition 10, p. 9: for any constants `c, α, β > 0` it is NP-hard to decide whether a 2-CSP
`C` with alphabet `Σ` on a constraint graph of degree `D` has `unsat(C) = 0` or
`unsat(C) ≥ c |Σ|^α / D^β` (promise problem; degree read as `D`-regular, `D ≥ 1`). -/
theorem proposition_10 (c α β : ℝ) (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β) :
    PromiseNPHard gapCSPYes (gapCSPNo c α β) := by sorry

end ProductStateApprox
