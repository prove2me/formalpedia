-- Prove2me | Theorems.hex_82.hex_14.Thm_FullHolant_Supplement_remark_F_A_5_two_copy_necessary
-- name    : FullHolant.Supplement.remark_F_A_5_two_copy_necessary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:25:15.807814+00:00
-- url     : https://prove2.me/theorems/821482ae-5a30-429c-8667-302539b9a203
-- title:
--   Remark F.A.5 — the one-loop arrays (F.57) pass (F.59)–(F.60) for an explicit coefficient vector whose two-copy array (F.58) is $(t,2,-2,-2,2,t)$
-- statement:
--   Let $U = \{1,\dots,6\}$. Order the twenty triples $S = \{s_0 < s_1 < s_2\} \subseteq U$ lexicographically, and give them the coefficients
--   $$(q_S) = (1,-1,-1,1,i,-i,-1,1,-i,-i,-i,-i,-1,1,-i,i,-1,1,1,-1).$$
--   Order weight-two strings as $W_4 = (0011, 0101, 0110, 1001, 1010, 1100)$. For a quaternary EO array $z = (z_0,\dots,z_5)$ indexed by $W_4$, put
--   $$P_0 = z_0 z_5, \qquad P_1 = z_1 z_4, \qquad P_2 = z_2 z_3 .$$
--   Condition (F.59) says $z_k = 0 \iff z_{5-k} = 0$ for $k = 0,1,2$. Condition (F.60) says
--   $$P_0 P_1 P_2 = 0 \quad\text{and}\quad P_a P_b (P_a^2 - P_b^2) = 0 \quad (0 \le a < b \le 2).$$
--
--   1. All twenty coefficients $q_S$ are nonzero.
--   2. **Loop arrays pass.** For every pair $i < j$ in $U$, let $v_0 < v_1 < v_2 < v_3$ be the residual variables and $R_w = \{v_r : w_r = 1\}$. The loop array
--   $$(\partial_{ij} Q)(w) = q_{R_w \cup \{i\}} + q_{R_w \cup \{j\}}, \qquad w \in W_4,$$
--   satisfies (F.59) and (F.60).
--   3. **The two-copy array fails.** Take $A = B = \{1,2\}$, $I_A = I_B = \{3,4,5,6\}$, and the bijection $\pi$ fixing $3, 4$ and swapping $5, 6$. For $xy \in W_4$ with $x, y \in \{0,1\}^2$, the sum part of (F.58),
--   $$\sum_{T \subseteq I_A,\ |T| = 3 - \mathrm{wt}(x)} q_{A_x \cup T}\; q_{B_y \cup (I_B \setminus \pi(T))},$$
--   equals $(0, 2, -2, -2, 2, 0)$. So $C_{A,B,\pi} = (t, 2, -2, -2, 2, t)$, and for every $t \neq 0$
--   $$P_0 P_1 P_2 = t^2 \cdot 4 \cdot 4 \neq 0,$$
--   violating (F.60).
--
--   Since every quaternary member of $\mathcal B^0_\times$ satisfies (F.59)–(F.60), the fifteen loop arrays are consistent with $\mathcal B^0_\times$ while this two-copy array is not. The one-loop conditions alone therefore cannot imply Theorem F.A.4, and the two-copy arrays are necessary.
--
--   **Formalization Note.** Coefficients are Gaussian integers (`GaussianInt`), so items 1–3 are exact finite computations checked by `decide`. Subsets of $U$ are `Finset ℕ`, and the arrays are lists indexed in the order $W_4$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Remark F.A.5 ('Why the two-copy arity-six arrays are necessary'), p.F-76 (PDF p.95), with W_4 = (0011,0101,0110,1001,1010,1100) on p.F-75 (PDF p.93), Equations (F.57)–(F.60) on pp.F-75–F-76.

import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Sublists

namespace FullHolant.Supplement

theorem remark_F_A_5_two_copy_necessary :
    let tri : List (List ℕ) :=
      [[1,2,3],[1,2,4],[1,2,5],[1,2,6],[1,3,4],[1,3,5],[1,3,6],[1,4,5],[1,4,6],[1,5,6],
       [2,3,4],[2,3,5],[2,3,6],[2,4,5],[2,4,6],[2,5,6],[3,4,5],[3,4,6],[3,5,6],[4,5,6]]
    let I : GaussianInt := ⟨0, 1⟩
    let val : List GaussianInt :=
      [1, -1, -1, 1, I, -I, -1, 1, -I, -I, -I, -I, -1, 1, -I, I, -1, 1, 1, -1]
    let q : Finset ℕ → GaussianInt := fun S =>
      ((tri.zip val).find? (fun p => decide (p.1.toFinset = S))).elim 0 Prod.snd
    let W4 : List (List ℕ) :=
      [[0,0,1,1],[0,1,0,1],[0,1,1,0],[1,0,0,1],[1,0,1,0],[1,1,0,0]]
    let sel : List ℕ → List ℕ → Finset ℕ := fun vs w =>
      (((vs.zip w).filter (fun p => p.2 = 1)).map Prod.fst).toFinset
    let loop : ℕ → ℕ → List GaussianInt := fun i j =>
      W4.map (fun w =>
        let R := sel ((List.range' 1 6).filter (fun v => v ≠ i ∧ v ≠ j)) w
        q (insert i R) + q (insert j R))
    let good : List GaussianInt → Prop := fun z =>
      (z.getD 0 0 = 0 ↔ z.getD 5 0 = 0) ∧ (z.getD 1 0 = 0 ↔ z.getD 4 0 = 0) ∧
      (z.getD 2 0 = 0 ↔ z.getD 3 0 = 0) ∧
      (let P : ℕ → GaussianInt := fun k => z.getD k 0 * z.getD (5 - k) 0
       P 0 * P 1 * P 2 = 0 ∧ P 0 * P 1 * (P 0 ^ 2 - P 1 ^ 2) = 0 ∧
       P 0 * P 2 * (P 0 ^ 2 - P 2 ^ 2) = 0 ∧ P 1 * P 2 * (P 1 ^ 2 - P 2 ^ 2) = 0)
    let π : ℕ → ℕ := fun u => if u = 5 then 6 else if u = 6 then 5 else u
    let twoCopySum : List GaussianInt :=
      W4.map (fun w =>
        let x := w.take 2
        let y := w.drop 2
        (([3,4,5,6].sublists.filter (fun T => T.length + x.sum = 3)).map (fun T =>
          q (sel [1,2] x ∪ T.toFinset) *
            q (sel [1,2] y ∪ ([3,4,5,6].toFinset \ (T.map π).toFinset)))).sum)
    (∀ v ∈ val, v ≠ 0) ∧
    (∀ i ∈ List.range' 1 6, ∀ j ∈ List.range' 1 6, i < j → good (loop i j)) ∧
    twoCopySum = [0, 2, -2, -2, 2, 0] ∧
    (∀ t : ℂ, t ≠ 0 → (t * t) * (2 * 2) * ((-2) * (-2)) ≠ 0) := by sorry

end FullHolant.Supplement
