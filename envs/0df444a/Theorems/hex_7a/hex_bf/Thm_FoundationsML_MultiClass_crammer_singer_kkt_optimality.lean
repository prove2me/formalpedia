-- Prove2me | Theorems.hex_7a.hex_bf.Thm_FoundationsML_MultiClass_crammer_singer_kkt_optimality
-- name    : FoundationsML.MultiClass.crammer_singer_kkt_optimality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:25.522979+00:00
-- url     : https://prove2.me/theorems/7abf5b0c-4a87-5452-9774-16fb810b57c7
-- title:
--   KKT optimality for the multiclass-SVM dual: $\tau$ optimal iff $\psi_i=0$ for all $i$ (Crammer–Singer, Eqs. (21)–(32))
-- statement:
--   This is the optimality criterion behind the example-selection rule of Crammer and Singer, *On the algorithmic implementation of multiclass kernel-based vector machines* (JMLR 2001, Section 5, Eqs. (21)–(32)).
--
--   **The dual problem (15).** Let $K\in\mathbb R^{m\times m}$ be a symmetric positive semidefinite kernel matrix, $\beta\in\mathbb R$, labels $y_1,\dots,y_m\in\{1,\dots,k\}$, and $\delta_{ir}=\mathbf 1[y_i=r]$. The problem is
--   $$
--   \min_\tau\ Q(\tau)=\frac12\sum_{i,j}K_{ij}\sum_r\tau_{ir}\tau_{jr}-\beta\sum_{i,r}\tau_{ir}\delta_{ir}\qquad\text{subject to}\quad\tau_{ir}\le\delta_{ir},\quad\sum_r\tau_{ir}=0 .
--   $$
--   For a feasible $\tau$ define the confidences (Eq. (23))
--   $$
--   F_{ir}=\sum_jK_{ij}\tau_{jr}-\beta\delta_{ir}
--   $$
--   and
--   $$
--   \psi_i=\max_rF_{ir}-\min_{r:\ \tau_{ir}<\delta_{ir}}F_{ir}\qquad\text{(Eq. (32))}.
--   $$
--
--   **Statement.** A feasible $\tau$ is a minimizer of (15) if and only if, for every $i$,
--   $$
--   \max_rF_{ir}\le\min_{r:\ \tau_{ir}<\delta_{ir}}F_{ir}\qquad\text{(Eq. (31))},
--   $$
--   that is, if and only if $\psi_i=0$ for all $i$.
--
--   The algorithm stops when all $\psi_i\le\epsilon$, and on each round updates the example with the largest $\psi_i$.
--
--   **Formalization Note.** Condition (31) is stated as: for all $i$, $r$, $s$, if $\tau_{ir}<\delta_{ir}$ then $F_{is}\le F_{ir}$. This is equivalent to $\psi_i=0$, since for feasible $\tau$ the index set $\{r:\tau_{ir}<\delta_{ir}\}$ is nonempty and hence $\psi_i\ge0$. Positive semidefiniteness is the hypothesis $\sum_{i,j}K_{ij}d_id_j\ge0$ for all $d\in\mathbb R^m$.
-- source:
--   Crammer, Singer, On the algorithmic implementation of multiclass kernel-based vector machines, JMLR 2:265-292, 2001 (https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf), Section 5, Eqs. (15), (21)-(32), pp. 274-276 ('the necessary and sufficient condition for a feasible vector tau to be an optimum for Eq. (15) is that psi_i = 0')

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem crammer_singer_kkt_optimality {m k : ℕ} (K : Fin m → Fin m → ℝ) (hKs : ∀ i j, K i j = K j i)
    (hKpsd : ∀ d : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, K i j * d i * d j) (β : ℝ) (y : Fin m → Fin k)
    (τ : Fin m → Fin k → ℝ) :
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let Q : (Fin m → Fin k → ℝ) → ℝ := fun t =>
      1 / 2 * ∑ i, ∑ j, K i j * ∑ r, t i r * t j r - β * ∑ i, ∑ r, t i r * δ i r
    let F : Fin m → Fin k → ℝ := fun i r => ∑ j, K i j * τ j r - β * δ i r
    (∀ i r, τ i r ≤ δ i r) → (∀ i, ∑ r, τ i r = 0) →
      ((∀ t : Fin m → Fin k → ℝ, (∀ i r, t i r ≤ δ i r) → (∀ i, ∑ r, t i r = 0) → Q τ ≤ Q t) ↔
        ∀ i r s, τ i r < δ i r → F i s ≤ F i r) := by sorry

end FoundationsML.MultiClass
