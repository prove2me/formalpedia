-- Prove2me | Theorems.hex_6e.hex_b9.Thm_IntConeFPT_exact_lp_rows_solver
-- name    : IntConeFPT.exact_lp_rows_solver
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-12-01T12:19:28.653773+00:00
-- url     : https://prove2.me/theorems/6eb99fb6-1074-5ce8-bd5d-8e26d28bb5f3
-- title:
--   A polynomial-time exact LP solver returning primal weights, an optimal dual and the common value
-- statement:
--   There is a function $F$, computable in polynomial time (multi-tape Turing machines, complexitylib), with the following property. Its input is a list of points $P_1,\dots,P_m\in\mathbb Q^k$ with costs $\gamma_i\in\mathbb Q$, a target $z\in\mathbb Q^k$ and a weight $n>0$. Whenever the linear program $\min\sum_i\lambda_i\gamma_i$ subject to $\lambda\ge 0$, $\sum_i\lambda_iP_i=z$, $\sum_i\lambda_i=n$ is feasible, $F$ returns an optimal $\lambda\in\mathbb Q^m$, a dual pair $(y,y_0)\in\mathbb Q^k\times\mathbb Q$ with $y\cdot P_i+y_0\le\gamma_i$ for all $i$, and the common value $V=\sum_i\lambda_i\gamma_i=y\cdot z+y_0 n$ (strong duality). Exact rational arithmetic throughout.
-- source:
--   Khachiyan (1979) and Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization (1988), Thm 6.4.9 (exact LP in polynomial time with dual solution); used in Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), Section 3 (proof of Lemma 13)

import Mathlib
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair

open Turing.MultiTapeTM

namespace IntConeFPT

theorem exact_lp_rows_solver :
    ∃ F : ((List (List ℚ × ℚ) × List ℚ) × ℚ) → (ℚ × (List ℚ × ℚ)) × List ℚ,
      ComputableInPolyTime F
        (encPair (encPair (encList (encPair (encList Encoding.encRat) Encoding.encRat))
          (encList Encoding.encRat)) Encoding.encRat)
        (encPair (encPair Encoding.encRat (encPair (encList Encoding.encRat) Encoding.encRat))
          (encList Encoding.encRat)) ∧
      ∀ (m k : ℕ) (P : Fin m → Fin k → ℚ) (γ : Fin m → ℚ) (zf : Fin k → ℚ) (n : ℚ), 0 < n →
        ∀ w : Fin m → ℚ, (∀ i, 0 ≤ w i) → ∑ i, w i = n → (∀ j, ∑ i, w i * P i j = zf j) →
        ∃ (lam : Fin m → ℚ) (yu : Fin k → ℚ) (y0 V : ℚ),
          F ((List.ofFn fun i => (List.ofFn (P i), γ i), List.ofFn zf), n) =
            ((V, (List.ofFn yu, y0)), List.ofFn lam) ∧
          (∀ i, 0 ≤ lam i) ∧ (∀ j, ∑ i, lam i * P i j = zf j) ∧ ∑ i, lam i = n ∧
          ∑ i, lam i * γ i = V ∧ (∀ i, ∑ j, yu j * P i j + y0 ≤ γ i) ∧
          V = ∑ j, yu j * zf j + y0 * n := by sorry

end IntConeFPT
