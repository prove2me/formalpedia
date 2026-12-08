-- Prove2me | Theorems.hex_c0.hex_53.Thm_FermiTrotter_proposition_2
-- name    : FermiTrotter.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:52.093478+00:00
-- url     : https://prove2.me/theorems/c0539e43-93c4-5201-a1c5-284e217c3f27
-- title:
--   Proposition 2 — commutation relations of $A^\dagger$, $A$, $N_l$, $N$
-- statement:
--   For all modes $j,k,l,m$ of $n$ spin orbitals:
--   1. $[A_l^\dagger A_m,A_j^\dagger]=\delta_{j,m}A_l^\dagger$ and $[A_l^\dagger A_m,A_k]=-\delta_{k,l}A_m$;
--   2. $[N_l,A_j^\dagger]=\delta_{l,j}A_j^\dagger$ and $[N_l,A_k]=-\delta_{l,k}A_k$;
--   3. $[N,A_j^\dagger]=A_j^\dagger$ and $[N,A_k]=-A_k$;
--   4. $[N_l,N_m]=0$.
--
--   Differences from the source: none.
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 2 (p. 11)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 2** (commutation relations of fermionic operators, p. 11). For all modes
`j, k, l, m`:
1. `[A†_l A_m, A†_j] = δ_{j,m} A†_l`, `[A†_l A_m, A_k] = −δ_{k,l} A_m`;
2. `[N_l, A†_j] = δ_{l,j} A†_j`, `[N_l, A_k] = −δ_{l,k} A_k`;
3. `[N, A†_j] = A†_j`, `[N, A_k] = −A_k`;
4. `[N_l, N_m] = 0`. -/
theorem proposition_2 (n : ℕ) (j k l m : Fin n) :
    (comm (cre l * ann m) (cre j) = (if j = m then (1 : ℂ) else 0) • cre l ∧
      comm (cre l * ann m) (ann k) = -((if k = l then (1 : ℂ) else 0) • ann m)) ∧
    (comm (num l) (cre j) = (if l = j then (1 : ℂ) else 0) • cre j ∧
      comm (num l) (ann k) = -((if l = k then (1 : ℂ) else 0) • ann k)) ∧
    (comm (numTot : Op n) (cre j) = cre j ∧ comm (numTot : Op n) (ann k) = -ann k) ∧
    comm (num l) (num m) = 0 := by sorry

end FermiTrotter
