-- Prove2me | Theorems.hex_75.hex_08.Thm_RenyiNonaddAllP_renyi_ranges_eq_68_69
-- name    : RenyiNonaddAllP.renyi_ranges_eq_68_69
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:43.068513+00:00
-- url     : https://prove2.me/theorems/75083ed1-fa94-5a9a-b48c-35dcba92e568
-- title:
--   Section VI-A, Eqs. (68)-(69): $B_{p,r}(\gamma)>4p\gamma/r$ gives nonadditivity; integral form and limit of $B_{p,r}(\gamma)/(p\gamma)$; ranges $p>\max\{1-r/4,0\}$
-- statement:
--   (a) For every integer $r\ge1$, $p>0$ and $\gamma>0$ with $B_{p,r}(\gamma)>4p\gamma/r$, the construction of the proof of Theorem I.1 with $t=1/(1+\gamma)$ violates additivity: for all sufficiently large $k$, in every Section-III model with these $k,t$, almost surely for all sufficiently large $n$, $S^{\min}_p(\Theta_n\otimes\overline\Theta_n)<S^{\min}_p(\Theta_n)+S^{\min}_p(\overline\Theta_n)$, $\Theta_n=\mathcal E_{k,r}\circ\Phi_n$. (b) With $x=1+\gamma/r^2$,
--   $$\frac{B_{p,r}(\gamma)}{p\gamma}=\frac1{x-1}\int_1^x(x-s)s^{p-2}\,ds\ \longrightarrow\ \begin{cases}(1-p)^{-1},&0<p<1,\\+\infty,&p\ge1,\end{cases}\qquad\gamma\to\infty.\qquad(68)$$
--   (c) Consequently, for $p>\max\{1-r/4,0\}$, $B_{p,r}(\gamma)>4p\gamma/r$ for all sufficiently large $\gamma$, which gives the ranges of (69) ($r=1$: $p>3/4$; $r=2$: $p>1/2$; $r=3$: $p>1/4$; $r\ge4$: $p>0$).
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: E_{k,r} : M_k → B(A^asym_{k,r}), dim A^asym = C(k,r) → antisymChannel k r X = (k/C(k,r)) Π (X ⊗ I^{⊗(r−1)}) Π as a k^r × k^r matrix on (C^k)^{⊗r} (indices Fin r → Fin k), supported on A^asym; reason: the source identifies B(A_ℓ) with operators Y = Π Y Π (Appendix B, p. 20); the extra eigenvalues are 0 and contribute nothing to S_p for p > 0
--   - encoding: S^min_p(Φ) = min_ρ S_p(Φ(ρ)) → Smin p Φ = sInf of S_p(Φ ρ) over density matrices ρ; reason: nonempty (input dimension ≥ 1), bounded below by 0, attained by compactness; inf = min
--   - encoding: probability space (unspecified) → probability spaces Ω : Type (universe 0) quantified inside the statement; reason: the statement concerns laws of random matrices, which are realized on Type-valued spaces
--   - reading: "the same argument applies … whenever B_{p,r}(γ) > 4pγ/r"; "choosing γ sufficiently large proves nonadditivity for p > max{1 − r/4, 0}" → (a) for all sufficiently large k, a.s. eventually in n, the violation for (Θ_n, Θ̄_n); (c) ∀ᶠ γ in atTop, B_{p,r}(γ) > 4pγ/r; reason: these are the conclusions of the argument of the proof of Theorem I.1 (pp. 11-12) that the sentence invokes; the table (69) is the instance r = 1, 2, 3, ≥ 4 of (c)
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section VI-A, Eqs. (68)-(69), p. 12 (PDF 12)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Section VI-A, Eqs. (68)-(69)** (arXiv:2607.15210v2, p. 12). (a) For every integer `r ≥ 1`, `p > 0`
and `γ > 0` with `B_{p,r}(γ) > 4pγ/r`, the construction with `t = 1/(1+γ)` violates additivity:
for all sufficiently large `k`, in every Section-III model, almost surely for all large `n`,
`S^min_p(Θ_n ⊗ Θ̄_n) < S^min_p(Θ_n) + S^min_p(Θ̄_n)`. (b) With `x = 1 + γ/r²`,
`B_{p,r}(γ)/(pγ) = (x−1)⁻¹ ∫_1^x (x − s) s^{p−2} ds` (68), which tends to `(1−p)⁻¹` for `0 < p < 1`
and to `+∞` for `p ≥ 1` as `γ → ∞`. (c) For `p > max{1 − r/4, 0}`, `B_{p,r}(γ) > 4pγ/r` for all
sufficiently large `γ` (the ranges (69)). -/
theorem renyi_ranges_eq_68_69 :
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 0 < p → ∀ γ : ℝ, 0 < γ → 4 * p * γ / (r : ℝ) < Bpr p r γ →
      ∀ᶠ k in atTop, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (M : HaarProjSeq Ω μ k (1 / (1 + γ))), M.Indep →
        ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
          Smin p (QFairEx.kronMap (Theta k r (M.P n ω)) (conjChan (Theta k r (M.P n ω)))) <
            Smin p (Theta k r (M.P n ω)) + Smin p (conjChan (Theta k r (M.P n ω)))) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 0 < p → ∀ γ : ℝ, 0 < γ →
      Bpr p r γ / (p * γ) = (1 / (γ / (r : ℝ) ^ 2)) *
        ∫ s in (1 : ℝ)..(1 + γ / (r : ℝ) ^ 2), (1 + γ / (r : ℝ) ^ 2 - s) * s ^ (p - 2)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 0 < p → p < 1 →
      Tendsto (fun γ : ℝ => Bpr p r γ / (p * γ)) atTop (𝓝 (1 / (1 - p)))) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun γ : ℝ => Bpr p r γ / (p * γ)) atTop atTop) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ p : ℝ, max (1 - (r : ℝ) / 4) 0 < p →
      ∀ᶠ γ in atTop, 4 * p * γ / (r : ℝ) < Bpr p r γ) := by sorry

end RenyiNonaddAllP
