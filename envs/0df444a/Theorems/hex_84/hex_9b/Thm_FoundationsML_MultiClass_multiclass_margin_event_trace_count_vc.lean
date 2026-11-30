-- Prove2me | Theorems.hex_84.hex_9b.Thm_FoundationsML_MultiClass_multiclass_margin_event_trace_count_vc
-- name    : FoundationsML.MultiClass.multiclass_margin_event_trace_count_vc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:33:38.636014+00:00
-- url     : https://prove2.me/theorems/849bda1b-6e17-571c-9287-7ffd6f21f0c0
-- title:
--   Trace count of multiclass margin events of $N$-averages for a base class of VC-dimension $d$ (Schapire et al., App. A, Thm 6, infinite $\mathcal H$)
-- statement:
--   This is the combinatorial step in the multiclass extension of the margin bound of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, Appendix A, proof of Theorem 6, case of an infinite base class, p. 27). It bounds the number of traces that multiclass margin events of $N$-fold averages leave on a sample, when the base class has VC-dimension $d$.
--
--   **Setting.**
--
--   1. $Y$ is a finite label set with $k=|Y|\ge2$ labels.
--   2. $\mathcal H$ is a class of base hypotheses $h:X\times Y\to\{0,1\}$ with VC-dimension $d\ge1$, viewed as a class of subsets of $X\times Y$.
--   3. $\mathcal C_N$ is the set of averages $g=\frac1N\sum_{j=1}^Nh_j$ of $N\ge1$ base hypotheses.
--   4. The margin of $g$ on $(x,y)$ is $\operatorname{margin}(g,x,y)=g(x,y)-\max_{y'\ne y}g(x,y')$.
--   5. $x_1,\dots,x_m\in X$ and $y_1,\dots,y_m\in Y$ form a sample, with $d\le km$.
--
--   **Statement.**
--
--   1. (Sauer's lemma on the $km$ points $(x_i,y)$.)
--   $$
--   \big|\{(h(x_i,y))_{i\le m,\,y\in Y}:h\in\mathcal H\}\big|\le\sum_{i=0}^d\binom{km}i\le\Big(\frac{emk}d\Big)^d .
--   $$
--   2. The number of value tables of $\mathcal C_N$ satisfies
--   $$
--   \big|\{(g(x_i,y))_{i\le m,\,y\in Y}:g\in\mathcal C_N\}\big|\le\Big(\frac{emk}d\Big)^{dN}.
--   $$
--   3. The number of margin vectors satisfies
--   $$
--   \big|\{(\operatorname{margin}(g,x_1,y_1),\dots,\operatorname{margin}(g,x_m,y_m)):g\in\mathcal C_N\}\big|\le\Big(\frac{emk}d\Big)^{dN}.
--   $$
--   4. For $\mathcal A=\{\{(x,y):\operatorname{margin}(g,x,y)>\theta/2\}:g\in\mathcal C_N,\ \theta>0\}$ there is a family of at most
--   $$
--   (N+1)\Big(\frac{emk}d\Big)^{dN}
--   $$
--   subsets of $\{1,\dots,m\}$ containing every trace $\{i:\operatorname{margin}(g,x_i,y_i)>\theta/2\}$. Hence $s(\mathcal A,m)\le(N+1)(emk/d)^{dN}$.
--
--   This is the input to Devroye's uniform-convergence lemma that turns the finite-class multiclass margin bound into the bound for base classes of finite VC-dimension.
--
--   **Formalization Note.** Base hypotheses are Boolean functions on $X\times Y$, read as $0/1$-valued. The VC-dimension uses the platform's `HasVCDim`, and an average is indexed by a tuple $v:\mathrm{Fin}\,N\to\mathcal H$. Traces are recorded as subsets of sample indices.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Appendix A, proof of Theorem 6, case of infinite H, p. 27 (Sauer's lemma on {(x_i,y)}, the bounds (emk/d)^{dN} on g-vectors and margin vectors, and s(A,m) <= (N+1)(emk/d)^{dN})

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim

namespace FoundationsML.MultiClass

open FoundationsML.RademacherVC Finset in
theorem multiclass_margin_event_trace_count_vc {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (H : Set (X × Y → Bool)) (d m N : ℕ)
    (hH : HasVCDim H d) (hd : 1 ≤ d) (hdm : d ≤ m * Fintype.card Y) (hN : 0 < N)
    (x : Fin m → X) (y : Fin m → Y) :
    (Nat.card {t : Fin m → Y → Bool // ∃ h ∈ H, t = fun i l => h (x i, l)} : ℝ) ≤
      (Real.exp 1 * m * Fintype.card Y / d) ^ d ∧
    ((Set.range (fun v : Fin N → H => fun i l =>
        (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, l) then 1 else 0))).ncard : ℝ) ≤
      (Real.exp 1 * m * Fintype.card Y / d) ^ (d * N) ∧
    ((Set.range (fun v : Fin N → H => fun i =>
        (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, y i) then 1 else 0) -
          (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
            (fun l => (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, l) then 1 else 0)))).ncard
        : ℝ) ≤ (Real.exp 1 * m * Fintype.card Y / d) ^ (d * N) ∧
    ∃ 𝒜 : Finset (Finset (Fin m)),
      (𝒜.card : ℝ) ≤ (N + 1) * (Real.exp 1 * m * Fintype.card Y / d) ^ (d * N) ∧
      ∀ (v : Fin N → H) (θ : ℝ), 0 < θ →
        univ.filter (fun i => θ / 2 <
          (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, y i) then 1 else 0) -
          (univ.erase (y i)).sup' univ_nontrivial.erase_nonempty
            (fun l => (1 / (N : ℝ)) * ∑ k, (if (v k : X × Y → Bool) (x i, l) then 1 else 0))) ∈ 𝒜 := by sorry

end FoundationsML.MultiClass
