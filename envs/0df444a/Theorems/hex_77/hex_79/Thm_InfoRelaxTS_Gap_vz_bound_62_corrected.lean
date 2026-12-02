-- Prove2me | Theorems.hex_77.hex_79.Thm_InfoRelaxTS_Gap_vz_bound_62_corrected
-- name    : InfoRelaxTS.Gap.vz_bound_62_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:36:37.49373+00:00
-- url     : https://prove2.me/theorems/77795f35-5dac-5042-a7d6-3c16f60e7920
-- title:
--   Corrected V-Zero gap bound: Theorem 3 (62) with coefficient $2\sqrt{2\log T}$
-- statement:
--   This is a corrected form of the IRS.V-Zero suboptimality-gap bound (62) in Theorem 3 of Min, Maglaras and Moallemi. It holds with a doubled confidence coefficient and an explicit tail term of order $K$.
--
--   **Setting.** Consider a $K$-armed bandit whose rewards follow natural exponential families with $L$-smooth log-partition functions ($A_a''\le L$). Each arm has a proper conjugate prior $y_a=(\xi_a,\nu)$ with the common pseudo-count $\nu>0$. Let $\pi^{\mathrm{Irs.V\text{-}Zero}}$ be the IRS policy induced by the V-Zero penalty, with arbitrary measurable tie-breaking (an optimal-allocation selector and an argmax selector), and let $W^{\mathrm{Irs.V\text{-}Zero}}(T,y)$ be its performance bound.
--
--   **Claim.** For every horizon $T\ge 2$, writing $z_T=\sqrt{2\log T}$,
--
--   $$
--   W^{\mathrm{Irs.V\text{-}Zero}}(T,y)-V(\pi^{\mathrm{Irs.V\text{-}Zero}},T,y)\le\sqrt L\left(\frac{K+1}{z_T\sqrt\nu}+2z_T\Big(\frac{K}{\sqrt\nu}+2\sqrt{KT}-\frac13\sqrt{\frac TK}\Big)\right).
--   $$
--
--   **Relation to the paper.** The paper's (62) has the same bracket but coefficient $z_T$ instead of $2z_T$, and tail term $1/\sqrt\nu$ instead of $(K+1)/(z_T\sqrt\nu)$. Its proof uses (278), $Q(a^*)-Q(a)=\max_n\hat\mu(a^*,n)-\hat\mu(a,0)$, which fails when the deviating arm $a$ is used in the clairvoyant optimal allocation, and it applies the single-arm tail bound (238) to the random arm $a^*$. This statement replaces (278) by the valid one-sided-per-arm bound
--
--   $$
--   Q(a^*)-Q(a)\le\max_{n}\hat\mu(a^*,n)-\min_n\hat\mu(a,n),
--   $$
--
--   which leads to two-sided confidence intervals, hence the factor $2$, and it sums the Lemma 6 tail errors over all arms. The order $O(\sqrt{KT\log T})$ is unchanged; it matches the IRS.FH bound (61) up to the tail term.
--
--   **Formalization Note** $W^{\mathrm{Irs.V\text{-}Zero}}$ is `WVZ` (expected clairvoyant optimal allocation value of the posterior-mean paths), and $V$ is the recursive Bayesian value of the belief-Markov policy `vzPol`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Theorem 3 eq. (62) and its proof in Appendix D.4.4 eqs. (277)-(284); corrected via Lemma 3/Remark 11 (V-Zero), Lemma 6, Lemma 7 and the potential bound (266)-(275)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem vz_bound_62_corrected {K : ℕ} [NeZero K] (M : NEFModel K) (L ν : ℝ) (ξ : Fin K → ℝ) (T : ℕ)
    (sel : (Fin K → ℝ) → Fin K) (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hprior : ∀ a, IsProperPrior M a (ξ a, ν))
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (hasel : IsOptAllocSel asel) (hasel_meas : ∀ T', Measurable (asel T'))
    (hT : 2 ≤ T) :
    WVZ M T (fun a => (ξ a, ν)) - V M (vzPol M asel sel) T (fun a => (ξ a, ν)) ≤
      Real.sqrt L * (((K : ℝ) + 1) / (Real.sqrt (2 * Real.log T) * Real.sqrt ν) +
        2 * Real.sqrt (2 * Real.log T) *
        ((K : ℝ) / Real.sqrt ν + 2 * Real.sqrt ((K : ℝ) * T)
          - (1 / 3) * Real.sqrt ((T : ℝ) / K))) := by sorry

end InfoRelaxTS.Gap
