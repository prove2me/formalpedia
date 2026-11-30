-- Prove2me | Theorems.hex_9b.hex_23.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_margin_bound_finite_all_theta
-- name    : FoundationsML.MultiClass.ecoc_loss_decoding_margin_bound_finite_all_theta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:43.179674+00:00
-- url     : https://prove2.me/theorems/9b238520-3314-4c2f-9ef8-1662bfc60bc1
-- title:
--   Loss-based ECOC margin bound for all $\theta$, finite base class (Allwein–Schapire–Singer Thm 3)
-- statement:
--   This is the margin-based generalization bound for loss-based decoding of output codes, holding simultaneously for all margins $\theta\in(0,1]$, all decoding scales $\eta>0$ and all combined hypotheses. It is Theorem 3 of Allwein, Schapire and Singer, *Reducing multiclass to binary: a unifying approach for margin classifiers*, JMLR 1:113–141, 2000, Section 5, for a **finite** class of base hypotheses. Their theorem is stated "for all $\theta>0$"; here the uniformity over $\theta$ is obtained by the dyadic union bound of Schapire–Singer (1999, Appendix B, Eqs. (B.6)–(B.7)).
--
--   **Setting.** As in the fixed-margin version:
--
--   1. $\mathcal D$ is a distribution on $X\times Y$, where $Y$ is a finite label set with at least two labels.
--   2. $M\in[-1,1]^{Y\times\ell}$ is a code matrix with $\ell\ge2$ columns.
--   3. $\{h_j:j\in J\}$ is a finite nonempty family of measurable $\{-1,+1\}$-valued base hypotheses on $X\times\{1,\dots,\ell\}$.
--   4. $f=\sum_j\alpha_jh_j$ is a convex combination.
--
--   The margin is
--   $$
--   \operatorname{margin}_\eta(f,x,y)=\frac12\Big(\nu_\eta(f,x,y)-\max_{r\ne y}\nu_\eta(f,x,r)\Big),\qquad\nu_\eta(f,x,r)=-\frac1\eta\ln\Big(\frac1\ell\sum_se^{-\eta M(r,s)f(x,s)}\Big).
--   $$
--
--   **Statement.** Let $m,N\ge1$ and $\delta>0$. With probability at least $1-\delta$ over $S\sim\mathcal D^m$ (as an outer measure), for every $\theta\in(0,1]$, every $\eta>0$ and every $f$,
--   $$
--   \Pr_{\mathcal D}\big[\operatorname{margin}_\eta(f)\le0\big]\le\Pr_S\big[\operatorname{margin}_\eta(f)\le\theta\big]+4\ell e^{-N\theta^2/128}+\sqrt{\frac1{2m}\ln\frac{4\lceil32\ln\ell/\theta^2\rceil|J|^N}{\delta\theta}}.
--   $$
--
--   The deviation term is $\varepsilon(\theta/2,\delta\theta/4)$, where $\varepsilon(\theta,\delta')=4\ell e^{-N\theta^2/32}+\sqrt{\ln(\lceil8\ln\ell/\theta^2\rceil|J|^N/\delta')/(2m)}$ is the deviation of the fixed-margin bound.
--
--   **Formalization Note.** The ceiling is written $\lceil\ln\ell/(2(\theta/2/4)^2)\rceil$, which equals $\lceil32\ln\ell/\theta^2\rceil$. The event ranges over uncountably many parameters, and its probability is stated as the measure (outer measure) of the corresponding set of samples; no measurability assumption is needed.
-- source:
--   Allwein, Schapire, Singer, Reducing multiclass to binary: a unifying approach for margin classifiers, JMLR 1:113-141, 2000 (https://www.jmlr.org/papers/v1/allwein00a.html), Section 5, Theorem 3 (for all theta > 0), finite base class; uniformity in theta via Schapire-Singer 1999 Appendix B Eqs. (B.6)-(B.7)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset in
theorem ecoc_loss_decoding_margin_bound_finite_all_theta {X Y J : Type*} [MeasurableSpace X] [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype J] [Nonempty J]
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (h : J → X → Fin ℓ → ℝ) (hh : ∀ j x s, h j x s = 1 ∨ h j x s = -1)
    (hmeas : ∀ j s, Measurable fun x => h j x s)
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ) :
    let nuS : ℝ → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → ℝ := fun η Mr F =>
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * F s))))
    let margS : ℝ → (Fin ℓ → ℝ) → Y → ℝ := fun η F y =>
      (1 / 2) * (nuS η (M y) F - (univ.erase y).sup' univ_nontrivial.erase_nonempty
        (fun r => nuS η (M r) F))
    1 - δ ≤ (Measure.pi fun _ : Fin m => D).real
      {S | ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ η : ℝ, 0 < η → ∀ α : J → ℝ, (∀ j, 0 ≤ α j) →
        ∑ j, α j = 1 →
        D.real {z | margS η (fun s => ∑ j, α j * h j z.1 s) z.2 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            margS η (fun s => ∑ j, α j * h j (S i).1 s) (S i).2 ≤ θ).card : ℝ) +
          (4 * ℓ * Real.exp (-(N * (θ / 2 / 4) ^ 2 / 2)) +
            Real.sqrt (Real.log (⌈Real.log ℓ / (2 * (θ / 2 / 4) ^ 2)⌉₊ * Fintype.card J ^ N /
              (δ * θ / 4)) / (2 * m)))} := by sorry

end FoundationsML.MultiClass
