-- Prove2me | Theorems.hex_9c.hex_f0.Thm_IntConeFPT_simplex_rounding_polytime
-- name    : IntConeFPT.simplex_rounding_polytime
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-12-01T12:20:02.967461+00:00
-- url     : https://prove2.me/theorems/9cf08898-9586-5247-ba8c-c30a708490c2
-- title:
--   Polynomial-time simplex rounding of a rational polyhedron (Lenstra), with height bounds
-- statement:
--   There is a polynomial-time function $f$ (multi-tape Turing machines, complexitylib) that, given $k$ and a rational system $Lw\le b$ describing $P\subseteq\mathbb Q^k$, either fails or returns the Gram matrix $G=M^{-\top}(I+\mathbf 1\mathbf 1^\top)M^{-1}$ and the centroid of a simplex with vertices $V_0,\dots,V_k\in P$ ($M$ = edge matrix, $\det M\neq 0$) such that every real point of the polyhedron has barycentric coordinates of absolute value at most $3/2$ with respect to the simplex; all vertex coordinates have height at most $\mathrm{vb}(2X+1+\mathrm{vb}(2X+1))$ when the input entries have height at most $X$ (with $\mathrm{vb}(X)=2^k((k!X^{k(k+2)})^2X)^k$). If $P$ is nonempty, bounded and has a point at which every row with nonzero normal is strict, then $f$ succeeds.
-- source:
--   H. W. Lenstra Jr., Integer programming with a fixed number of variables, Math. Oper. Res. 8 (1983), §2 (rounding by simplices of maximal volume); used in Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), Lemma 13

import Mathlib
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

open Turing.MultiTapeTM

namespace IntConeFPT

theorem simplex_rounding_polytime :
    ∃ f : ℕ × List (List ℚ × ℚ) → Option (List (List ℚ) × List ℚ),
      ComputableInPolyTime f
        (encPair encUnary (encList (encPair (encList Encoding.encRat) Encoding.encRat)))
        (encOption (encPair (encList (encList Encoding.encRat)) (encList Encoding.encRat))) ∧
      ∀ (k : ℕ) (L : List ((Fin k → ℚ) × ℚ)),
        let rows : List (List ℚ × ℚ) := L.map fun r => (List.ofFn r.1, r.2)
        let PQ : Set (Fin k → ℚ) := {w | ∀ r ∈ L, r.1 ⬝ᵥ w ≤ r.2}
        let PR : Set (Fin k → ℝ) := {x | ∀ r ∈ L, ∑ j, (r.1 j : ℝ) * x j ≤ (r.2 : ℝ)}
        let Ht : ℕ → ℚ → Prop := fun X q => q.num.natAbs ≤ X ∧ q.den ≤ X
        let vb : ℕ → ℕ := fun X => 2 ^ k * ((k.factorial * X ^ (k * (k + 2))) ^ 2 * X) ^ k
        (∀ o, f (k, rows) = some o →
          ∃ V : Fin (k + 1) → Fin k → ℚ,
            let M : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun s t => (V t.succ - V 0) s
            let G : Matrix (Fin k) (Fin k) ℚ :=
              Matrix.transpose M⁻¹ * (1 + Matrix.of fun _ _ => (1 : ℚ)) * M⁻¹
            o = (List.ofFn fun s => List.ofFn (G s), List.ofFn fun s => (∑ i, V i s) / (k + 1)) ∧
            M.det ≠ 0 ∧ (∀ i, V i ∈ PQ) ∧
            (∀ x ∈ PR, ∀ l : Fin (k + 1) → ℝ, ∑ i, l i = 1 →
              ∑ i, l i • (fun s => (V i s : ℝ)) = x → ∀ i, |l i| ≤ 3 / 2) ∧
            ∀ X : ℕ, 1 ≤ X → (∀ r ∈ L, (∀ j, Ht X (r.1 j)) ∧ Ht X r.2) →
              ∀ i s, Ht (vb (2 * X + 1 + vb (2 * X + 1))) (V i s)) ∧
        ((∃ w, w ∈ PQ) →
          (∃ w0 : Fin k → ℚ, ∀ r ∈ L, (r.1 ≠ 0 → r.1 ⬝ᵥ w0 < r.2) ∧ (r.1 = 0 → 0 ≤ r.2)) →
          (∃ B : ℚ, ∀ w ∈ PQ, ∀ j, |w j| ≤ B) → (f (k, rows)).isSome) := by sorry

end IntConeFPT
