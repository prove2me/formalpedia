-- Prove2me | Theorems.hex_ca.hex_9f.Thm_FoundationsML_MultiClass_levy_distance_clipping_tail_bound
-- name    : FoundationsML.MultiClass.levy_distance_clipping_tail_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:28:49.304161+00:00
-- url     : https://prove2.me/theorems/ca9fa9f1-fb4c-5429-bb6d-868c3c8473b4
-- title:
--   Clipping at level $M$: $F_{f_M}=T_MF_f$ and $L(F_f,F_{f_M})\le P\{|f|\ge M\}$ (Koltchinskii–Panchenko)
-- statement:
--   In the proof of their Theorem 7, Koltchinskii and Panchenko compare the distribution of a function $f$ with that of its clipping $f_M=(f\wedge M)\vee(-M)$. They use the bounds $L(F_f,F_{f_M})\le P\{|f|\ge M\}$ and $L(F_{n,f},F_{n,f_M})\le P_n\{|f|\ge M\}$, which "easily follow from the definition of Lévy distance". Both are instances of the following statement about a probability measure on the line.
--
--   Let $\mu$ be a probability measure on $\mathbb R$ (the law of $f$ under $P$ or under $P_n$), and let $M\ge0$. Write $c_M(x)=\max\{-M,\min\{M,x\}\}$ for the clipping map. Write $F_\mu(t)=\mu((-\infty,t])$, and $F_{\mu\circ c_M^{-1}}$ for the distribution function of the image measure, that is, of the clipped variable. Then:
--
--   1. the clipped distribution function is the truncation of $F_\mu$:
--   $$
--   F_{\mu\circ c_M^{-1}}(t)=\begin{cases}0,&t<-M,\\ F_\mu(t),&-M\le t<M,\\ 1,&t\ge M;\end{cases}
--   $$
--   2. the Lévy distance between the two distribution functions is controlled by the tail mass:
--   $$
--   L\big(F_\mu,F_{\mu\circ c_M^{-1}}\big)\le\mu\{x:|x|\ge M\},
--   $$
--   where $L(F,G)=\inf\{\varepsilon>0:F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \forall t\}$.
--
--   Part 1 identifies the clipped distribution function with the truncation $T_MF_\mu$ used in inequality (4.7). Part 2 reduces convergence of empirical margin distributions to that of the truncated classes, given the tightness condition (4.1).
--
--   **Formalization Note** Distribution functions are $t\mapsto\mu.\mathrm{real}((-\infty,t])$, and the clipped law is `μ.map (fun x => max (-M) (min M x))`.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, proof of Theorem 7, p. 18: 'The following bounds easily follow from the definition of Levy distance: sup_f L(F_f, F_{f_M}) <= sup_f P{|f| >= M} and sup_f L(F_{n,f}, F_{n,f_M}) <= sup_f P_n{|f| >= M}', with f_M the clipping of f at levels -M, M (p. 16)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory
theorem levy_distance_clipping_tail_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M) :
    (∀ t, (μ.map (fun x => max (-M) (min M x))).real (Set.Iic t) =
      if t < -M then 0 else if t < M then μ.real (Set.Iic t) else 1) ∧
    sInf {ε : ℝ | 0 < ε ∧ ∀ t,
      μ.real (Set.Iic t) ≤ (μ.map (fun x => max (-M) (min M x))).real (Set.Iic (t + ε)) + ε ∧
      (μ.map (fun x => max (-M) (min M x))).real (Set.Iic t) ≤ μ.real (Set.Iic (t + ε)) + ε}
      ≤ μ.real {x : ℝ | M ≤ |x|} := by sorry

end FoundationsML.MultiClass
