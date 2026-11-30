-- Prove2me | Theorems.hex_9d.hex_fb.Thm_MulticolourRamsey_density_step_finset_positive_degrees
-- name    : MulticolourRamsey.density_step_finset_positive_degrees
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T14:27:29.38741+00:00
-- url     : https://prove2.me/theorems/9dfb479e-ef68-5a05-af97-174da7b54a96
-- title:
--   Lemma 2.2 — a multicolour density step with positive trimmed degrees
-- statement:
--   Let $X$ be a nonempty finite set of vertices and let $r>0$. For each colour $j$ let $Y_j$ be a finite reservoir, $N_j(x)$ the neighbourhood of $x$, and $d_j$ a positive integer such that $|N_j(x)\cap Y_j|\ge d_j$ for every $x\in X$. Put $p_j=d_j/|Y_j|$ and fix tolerances $\alpha_j>0$.
--
--   There exist $x\in X$, a colour $i$, a threshold $\lambda\ge-1$, a subset $X'\subseteq X$, and subsets $Y'_j\subseteq N_j(x)\cap Y_j$ of size $d_j$. The set $X'$ has size at least $3^{-4r}\exp(-4r\sqrt{r}\sqrt{\lambda+1})|X|$. For every $y\in X'$, the overlap density $|N_i(y)\cap Y'_i|/d_i$ is at least $p_i+\lambda\alpha_i$, and $|N_j(y)\cap Y'_j|/d_j\ge p_j-\alpha_j$ for every colour $j$.
-- source:
--   Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197v2, Lemma 2.2 (pp. 4 and 9). https://arxiv.org/abs/2410.17197v2. Positive-degree finset form with prescribed degree lower bounds; choosing the minimum degree recovers the form used in the proof of Theorem 2.1.

import Mathlib
open scoped BigOperators
noncomputable section
open Classical

namespace MulticolourRamsey

theorem density_step_finset_positive_degrees
    {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (X : Finset V) (hX : X.Nonempty) (Y : Fin r → Finset V)
    (N : Fin r → V → Finset V) (d : Fin r → ℕ) (α : Fin r → ℝ)
    (hd : ∀ j, 0 < d j) (hα : ∀ j, 0 < α j)
    (hdeg : ∀ x ∈ X, ∀ j, d j ≤ (N j x ∩ Y j).card) :
    ∃ (x : V) (i : Fin r) (threshold : ℝ) (X' : Finset V) (Y' : Fin r → Finset V),
      x ∈ X ∧ -1 ≤ threshold ∧ X' ⊆ X ∧
      (1 / (3 : ℝ) ^ (4 * r)) * Real.exp (-(4 * (r : ℝ) * Real.sqrt r) *
        Real.sqrt (threshold + 1)) * (X.card : ℝ) ≤ (X'.card : ℝ) ∧
      (∀ j, Y' j ⊆ N j x ∩ Y j ∧ (Y' j).card = d j) ∧
      (∀ y ∈ X', (d i : ℝ) / (Y i).card + threshold * α i ≤
        ((N i y ∩ Y' i).card : ℝ) / d i) ∧
      (∀ y ∈ X', ∀ j, (d j : ℝ) / (Y j).card - α j ≤
        ((N j y ∩ Y' j).card : ℝ) / d j) := by sorry
end MulticolourRamsey
