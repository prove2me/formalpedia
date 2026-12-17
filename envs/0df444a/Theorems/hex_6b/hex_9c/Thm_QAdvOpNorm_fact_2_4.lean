-- Prove2me | Theorems.hex_6b.hex_9c.Thm_QAdvOpNorm_fact_2_4
-- name    : QAdvOpNorm.fact_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:27.927302+00:00
-- url     : https://prove2.me/theorems/6b9c3719-97f4-5b0e-a2b5-61f855423ce0
-- title:
--   Fact 2.4: one phase-oracle query raises the permutation database size by at most one
-- statement:
--   Let $R$ contain the query registers and any auxiliary registers. For every integer $P\ge0$, a phase-oracle query $O$ on $OR$ (QRPM, $H\in S_N$, responses in $\mathbb Z_N$) satisfies $O(L^{perm}_P\otimes\mathcal H_R)\subseteq L^{perm}_{P+1}\otimes\mathcal H_R$, where $L^{perm}_P=\mathrm{span}\{|v_\alpha\rangle:|\alpha|\le P\}$.
--
--   Differences from the source:
--   - generalization: a phase-oracle query on the query registers (x, u) contained in R → a phase-oracle query whose query (x, u) is any function q of the basis state of R; reason: with R = (X × Z_N) × R′ and q the projection this is the printed query; the Lean statement specializes to it
--   - encoding: O(L^perm_P ⊗ H_R) ⊆ L^perm_{P+1} ⊗ H_R → (Π^perm_{≤P} ⊗ I_R) v = v → (Π^perm_{≤P+1} ⊗ I_R)(O v) = O v; reason: membership in a subspace is invariance under its orthogonal projection
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Fact 2.4, p. 12

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Fact 2.4 (Database size increase for random permutations [ABC+26]; arXiv:2609.37467v1,
p. 12). Let `R` contain the query registers and any auxiliary registers. For every integer
`P ≥ 0`, a phase-oracle query `O` on `OR` satisfies `O(L^perm_P ⊗ H_R) ⊆ L^perm_{P+1} ⊗ H_R`
(QRPM, `H ∈ S_N`, responses in `Z_N`). The query registers of `R` are read off by the label map
`q : R → [N] × Z_N`. -/
theorem fact_2_4 (N : ℕ) (hN : 0 < N) (R : Type) [Fintype R] [DecidableEq R]
    (q : R → Fin N × Fin N) (P : ℕ) (v : Equiv.Perm (Fin N) × R → ℂ)
    (hv : tensorId R (projMat (permL N P)) *ᵥ v = v) :
    tensorId R (projMat (permL N (P + 1))) *ᵥ ((qrpmSpace N hN).purPhaseOp q *ᵥ v) =
      (qrpmSpace N hN).purPhaseOp q *ᵥ v := by sorry

end QAdvOpNorm
