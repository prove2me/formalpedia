-- Prove2me | Theorems.hex_8d.hex_d0.Thm_AHU_ArithLB_theorem_12_3
-- name    : AHU.ArithLB.theorem_12_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:57:18.516146+00:00
-- url     : https://prove2.me/theorems/8dd006eb-2903-5ff3-9afc-4f130bf6f34b
-- title:
--   Theorem 12.3 (corrected: q, c ≥ 1) — a $q\times c$ submatrix with $u^{\mathsf T}Sv\notin F$ for $u,v\ne0$ forces $q+c-1$ multiplications for $Mx$
-- statement:
--   Let $F$ be a field, $M$ an $r\times p$ matrix with entries in $F[a_1,\dots,a_n]$ and $x=[x_1,\dots,x_p]^{\mathsf T}$. Suppose $M$ has a submatrix $S$ with $q\ge1$ rows and $c\ge1$ columns such that for all $u\in F^q$ and $v\in F^c$, $u^{\mathsf T}Sv$ is an element of $F$ if and only if $u=0$ or $v=0$. Then every computation with respect to $F$ (inputs $a_1,\dots,a_n,x_1,\dots,x_p$) that computes the components of $Mx$ has at least $q+c-1$ multiplication steps.
--
--   Differences from the source:
--   - correction: a submatrix $S$ with $q$ rows and $c$ columns → $q\ge1$ and $c\ge1$; reason: with $q=0$ or $c=0$ the hypothesis on $S$ holds for every $M$ (one of $u$, $v$ is the empty vector, so $u^{\mathsf T}Sv=0\in F$ and "$u=0$ or $v=0$" is true), and the conclusion fails: $M=0$ of size $1\times2$ with $q=0$, $c=2$ (or $2\times1$ with $q=2$, $c=0$) is computed by the single step $f\leftarrow 0+0$ with no multiplication, while $q+c-1=1$. The proof uses $q\ge1$ (a nonzero $y\in F^q$) and $c\ge1$ (Theorem 12.2 needs at least one column); see DISPROOF.md.
--   - encoding: the submatrix $S$ → index maps `rows : Fin q → Fin r`, `cols : Fin c → Fin p`, $S_{ij}=M_{\mathrm{rows}\,i,\ \mathrm{cols}\,j}$, not required injective or increasing; reason: for $q,c\ge1$ the hypothesis forces both maps to be injective (two equal rows give $u=e_i-e_{i'}$ with $u^{\mathsf T}Sv=0$), and the order of rows and columns does not affect the hypothesis; same instances.
--   - encoding: indeterminates $a_1,\dots,a_n,x_1,\dots,x_p$ → `Fin n ⊕ Fin p`, 0-based, all available as inputs; "multiplications" → every `*` step (`mulCount`); reason: same instances.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 12.3, p. 439

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_a3.hex_42.Def_AHU_ArithLB_MatVec

open MvPolynomial

namespace AHU.ArithLB

/-- **Theorem 12.3** (Aho–Hopcroft–Ullman 1974, p. 439; corrected: `q, c ≥ 1`). Let `M` be an
`r × p` matrix with elements from `F[a_1, …, a_n]` and `x = [x_1, …, x_p]ᵀ`. Suppose `M` has a
submatrix `S` with `q ≥ 1` rows and `c ≥ 1` columns (rows `rows i`, columns `cols j`) such that
for all `u ∈ F^q`, `v ∈ F^c`, `uᵀ S v` is an element of `F` if and only if `u = 0` or `v = 0`.
Then any computation of `Mx` requires at least `q + c − 1` multiplications.

The book does not state `q, c ≥ 1`; with `q = 0` or `c = 0` the hypothesis holds for every `M`
and the conclusion fails (e.g. `M = 0`). -/
theorem theorem_12_3 {F : Type*} [Field F] {n p r q c : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (rows : Fin q → Fin r) (cols : Fin c → Fin p) (hq : 1 ≤ q) (hc : 1 ≤ c)
    (hS : ∀ (u : Fin q → F) (v : Fin c → F),
      (∃ f : F, ∑ i, ∑ j, C (u i) * M (rows i) (cols j) * C (v j) = C f) ↔ (u = 0 ∨ v = 0))
    (P : Computation (Fin n ⊕ Fin p) F) (hP : P.Computes (matVec M)) :
    q + c - 1 ≤ P.mulCount := by sorry
