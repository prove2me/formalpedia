-- Prove2me | Theorems.hex_9c.hex_b5.Thm_KDistinctLB_fact_3_5
-- name    : KDistinctLB.fact_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:22.910913+00:00
-- url     : https://prove2.me/theorems/9cb55a30-2485-5d37-9640-94ee172cd4a9
-- title:
--   Fact 3.5 — transfer operators commute with the input oracle
-- statement:
--   For a hidden computational problem, all $i\in[n]$, $c\in\mathbb Z_q$ and every type $\mu$,
--   $$O_{i,c}\Upsilon=\Upsilon O_{i,c},\qquad O_{i,c}\Upsilon_\mu=\Upsilon_\mu O_{i,c},$$
--   where $O_{i,c}$ acts on $\mathcal X$ on the right-hand sides and on $\mathcal Y$ on the left-hand sides.
--
--   Differences from the source:
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: p is a probability distribution with every p_μ > 0 → no hypothesis on p; reason: the identity holds for any real weights by the same computation
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 15, Fact 3.5

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical

namespace KDistinctLB

/-- **Fact 3.5** (arXiv:2604.05133v2, p. 15). The transfer operators commute with the input
oracle: for all `i`, `c` and `μ`, `O_{i,c} Υ = Υ O_{i,c}` and `O_{i,c} Υ_μ = Υ_μ O_{i,c}`. -/
theorem fact_3_5 {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I]
    [Fintype R] (P : HiddenProblem n q M I R) (i : Fin n) (c : ZMod q) (μ : M) :
    P.oracleY i c * P.Ups = P.Ups * oracleX i c ∧
      P.oracleY i c * P.UpsT μ = P.UpsT μ * oracleX i c := by sorry

end KDistinctLB
