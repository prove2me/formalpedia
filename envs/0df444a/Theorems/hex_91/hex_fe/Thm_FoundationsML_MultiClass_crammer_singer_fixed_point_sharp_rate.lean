-- Prove2me | Theorems.hex_91.hex_fe.Thm_FoundationsML_MultiClass_crammer_singer_fixed_point_sharp_rate
-- name    : FoundationsML.MultiClass.crammer_singer_fixed_point_sharp_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:39:03.587177+00:00
-- url     : https://prove2.me/theorems/91fe4b8e-ecde-5f33-88b0-b9052e65ec11
-- title:
--   Crammer–Singer fixed-point algorithm: Eqs. (41)–(42), sharp contraction $1-s/k$ below $\theta^\ast$, and failure of the $1-u/k$ rate
-- statement:
--   This theorem concerns the fixed-point algorithm of Crammer and Singer (*On the algorithmic implementation of multiclass kernel-based vector machines*, JMLR 2001, Section 6, Eqs. (39)–(42), Theorem 2, and the remark following it). Each step of their decomposition method solves a one-dimensional equation by this algorithm.
--
--   **Setting.** Let $k\ge1$ and $D\in\mathbb R^k$. Define
--   $$
--   F(\theta)=\frac1k\Big(\sum_{r=1}^k\max\{\theta,D_r\}\Big)-\frac1k,\qquad U(\theta)=\{r:\ D_r>\theta\},\qquad u(\theta)=|U(\theta)| .
--   $$
--   Let $\theta^\ast$ denote any fixed point of $F$, and put $s=u(\theta^\ast)$.
--
--   **Statement.**
--
--   1. (Eq. (41).) For every $\theta$,
--   $$F(\theta)=\Big(1-\frac{u(\theta)}k\Big)\theta+\frac1k\Big(\sum_{r\in U(\theta)}D_r-1\Big).$$
--   2. (Eq. (42).) If $F(\theta^\ast)=\theta^\ast$, then $s\ge1$ and
--   $$\theta^\ast=\frac1s\Big(\sum_{r\in U(\theta^\ast)}D_r-1\Big).$$
--   3. (Rate from below.) If $\theta\le\theta^\ast$, then $\theta\le F(\theta)\le\theta^\ast$ and
--   $$\theta^\ast-F(\theta)\le\Big(1-\frac sk\Big)(\theta^\ast-\theta).$$
--   4. (Rate from above.) If $\theta\ge\theta^\ast$, then $\theta^\ast\le F(\theta)\le\theta$ and
--   $$F(\theta)-\theta^\ast\le\Big(1-\frac{u(\theta)}k\Big)(\theta-\theta^\ast).$$
--   5. (Invariance and initialization.) If $\theta\le\max_rD_r$, then $F(\theta)\le\max_rD_r$. Moreover,
--   $$F\big(\min_rD_r\big)=\frac1k\Big(\sum_rD_r-1\Big).$$
--   6. (The rate $1-u/k$ fails from below.) Take $k=3$, $D=(10,\tfrac12,\tfrac25)$, $\theta=0$. Then $\theta^\ast=9$, $s=1$, $u(\theta)=3$, $\theta<D_3$ and $\theta<\theta^\ast$, but
--   $$|F(\theta)-\theta^\ast|>\Big(1-\frac{u(\theta)}3\Big)|\theta-\theta^\ast|=0 .$$
--
--   Items 2–4 recover Theorem 2: since $s\ge1$, and $u(\theta)\ge1$ whenever $\theta<\max_rD_r$, the error contracts by at least $1-\frac1k$ per iteration. They also show which count controls the rate. Below $\theta^\ast$ the rate is governed by $s$, which is fixed by $D$. Above $\theta^\ast$ it is governed by $u(\theta)$.
--
--   In the case $u>s$ (that is, $\theta_l<\theta^\ast$), the paper's proof derives the ratio bound $1-\frac uk$ from the upper bound $\theta_{l+1}\le(1-\frac uk)\theta_l+\frac uk\theta^\ast$. That inequality bounds $\theta^\ast-\theta_{l+1}$ from below, not from above. Item 6 shows that the intermediate bound is false; the correct factor in this case is $1-\frac sk$, by item 3. Hence the paper's remark that "the best convergence rate is obtained for large values of $u$" does not apply to starting points below $\theta^\ast$ such as $\theta_1=\min_rD_r$.
--
--   **Formalization Note.** $F$ and $U$ are written for general $k$ and $D$, so that item 6 can instantiate $k=3$. The maximum and minimum of $D$ are `Finset.sup'` and `Finset.inf'` over $\{1,\dots,k\}$.
-- source:
--   Crammer, Singer, On the Algorithmic Implementation of Multiclass Kernel-based Vector Machines, JMLR 2 (2001) 265-292, https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf, Section 6, pp. 278-280: Eqs. (39)-(42), Theorem 2 and its proof (case u > s), and the remark on the initialization theta_1 = min_r D_r

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem crammer_singer_fixed_point_sharp_rate :
    let F : (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ := fun k D θ => ((∑ r, max θ (D r)) - 1) / k
    let U : (k : ℕ) → (Fin k → ℝ) → ℝ → Finset (Fin k) := fun k D θ =>
      univ.filter (fun r => θ < D r)
    (∀ (k : ℕ) (hk : 0 < k) (D : Fin k → ℝ),
      (∀ θ, F k D θ = (1 - ((U k D θ).card : ℝ) / k) * θ + ((∑ r ∈ U k D θ, D r) - 1) / k) ∧
      (∀ θs, F k D θs = θs →
        1 ≤ (U k D θs).card ∧ θs = ((∑ r ∈ U k D θs, D r) - 1) / (U k D θs).card) ∧
      (∀ θs θ, F k D θs = θs → θ ≤ θs →
        θ ≤ F k D θ ∧ F k D θ ≤ θs ∧
        θs - F k D θ ≤ (1 - ((U k D θs).card : ℝ) / k) * (θs - θ)) ∧
      (∀ θs θ, F k D θs = θs → θs ≤ θ →
        F k D θ ≤ θ ∧ θs ≤ F k D θ ∧
        F k D θ - θs ≤ (1 - ((U k D θ).card : ℝ) / k) * (θ - θs)) ∧
      (∀ θ, θ ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) D →
        F k D θ ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) D) ∧
      F k D (univ.inf' (univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) D) = ((∑ r, D r) - 1) / k) ∧
    (∃ (D : Fin 3 → ℝ) (θs θ : ℝ), F 3 D θs = θs ∧ θ < D 2 ∧ θ < θs ∧
      (U 3 D θs).card = 1 ∧ (U 3 D θ).card = 3 ∧
      (1 - ((U 3 D θ).card : ℝ) / 3) * |θ - θs| < |F 3 D θ - θs|) := by sorry

end FoundationsML.MultiClass
