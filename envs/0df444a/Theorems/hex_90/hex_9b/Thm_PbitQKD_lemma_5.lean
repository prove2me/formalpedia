-- Prove2me | Theorems.hex_90.hex_9b.Thm_PbitQKD_lemma_5
-- name    : PbitQKD.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:56.75971+00:00
-- url     : https://prove2.me/theorems/909b7f9a-b737-5ff2-9043-bc6e0d4d12c8
-- title:
--   Lemma 5 (corrected: the comparison of bounds in (45) only where e(δ/(h√t), m′, r, d) < 1; 2r ≤ m′) — direct vs indirect estimate on an almost power state
-- statement:
--   Setting of Appendix C.1. A single site is $\mathbb C^d$. $\Sigma=\sum_{i=1}^ts_iL_i$ with Hermitian trace-orthonormal $L_i$ and real $s_i$; $m=tm'$ with $t,m'\ge1$. Let $\varrho$ be a $2m$-site almost power state $\varrho^{(\sigma)}_{2m,r}$ along a single-site state $\sigma$ (the reduction, over the reference systems, of a mixture of pure almost power states along a purification of $\sigma$), with $2r\le m'$. Measure $L_i$ spectrally on each of the $m'$ sites of the $i$-th group (groups $1,\dots,t$ fill the first $m$ sites) and the spectral measurement of $\Sigma$ on each of the next $m$ sites; $\langle\Sigma\rangle^{(m),\mathrm{ind}}_{\mathrm{emp}}=\sum_is_i\cdot(\text{mean }L_i\text{-outcome of group }i)$ and $\langle\Sigma\rangle^{(m),\mathrm{dir}}_{\mathrm{emp}}$ is the mean $\Sigma$-outcome. Probabilities are the Born law of this one product measurement. Let $e(\delta,N,r,w)=2^{-(\delta^2/4-H(r/N))N+w\log_2(N/2+1)}$ with $H$ the binary entropy in bits, $h=\|\Sigma\|_{HS}$ and $\delta>0$.
--
--   If $h>0$, then both
--   $$\Pr\big(|\langle\Sigma\rangle^{(m),\mathrm{dir}}_{\mathrm{emp}}-\langle\Sigma\rangle^{(m),\mathrm{ind}}_{\mathrm{emp}}|>2\delta\big)\le t\,e\big(\tfrac{\delta}{h\sqrt t},m',r,d\big)+e\big(\tfrac{\delta}{h},m,r,d\big)$$
--   and
--   $$\Pr\big(|\langle\Sigma\rangle^{(m),\mathrm{dir}}_{\mathrm{emp}}-\langle\Sigma\rangle^{(m),\mathrm{ind}}_{\mathrm{emp}}|>2\delta\big)\le (t+1)\,e\big(\tfrac{\delta}{h\sqrt t},m',r,d\big).$$
--   Moreover, whenever $e\big(\tfrac{\delta}{h\sqrt t},m',r,d\big)<1$, the two bounds compare as printed:
--   $$t\,e\big(\tfrac{\delta}{h\sqrt t},m',r,d\big)+e\big(\tfrac{\delta}{h},m,r,d\big)\le (t+1)\,e\big(\tfrac{\delta}{h\sqrt t},m',r,d\big).$$
--   If $h=0$ the probability is $0$.
--
--   Differences from the source:
--   - correction: (45) chains t·e(δ/(h√t), m′, r, d) + e(δ/h, m, r, d) ≤ (t+1)·e(δ/(h√t), m′, r, d) → two separate bounds on the probability, (a) by the first expression and (b) by the last, and (c) the comparison of the two expressions under e_a := e(δ/(h√t), m′, r, d) < 1; reason: the middle comparison is false in general (t = 2, m′ = 2, r = 0, d = 2, h = 1, δ = 0.1 give e_a ≈ 3.99, e_b ≈ 8.94, so t·e_a + e_b > (t+1)·e_a), but it holds whenever e_a < 1 (then e_b ≤ e_a, DISPROOF.md §1); both printed probability bounds are kept at full strength
--   - correction: C.1 assumes r ≤ ½·2m only → 2r ≤ m′; reason: evidence: the proof applies Fact 1 / Theorem 1 item 3 with n′ = m′, which needs r ≤ n′/2; excluded cases m′/2 < r ≤ m (the source proof does not cover them)
--   - encoding: δ/‖Σ‖_HS with Σ possibly 0 → separate clause: if ‖Σ‖_HS = 0 the probability is 0; the bounds are asserted for ‖Σ‖_HS > 0; reason: the printed bound divides by ‖Σ‖_HS; for Σ = 0 both means are 0 and the event is empty
--   - encoding: m′ = m/t sites per group, δ an accuracy, t observables → m = t·m′ with t, m′ ≥ 1, δ > 0; reason: the paper's 'each group has m′ = m/t subsystems'; nondegeneracy only
--   - reading: ϱ^(σ)_{2m,r}, the almost power state along σ of Theorem 1's proof (Step 3, p. 15) → AlmostAlong σ (2m) r ϱ: reduction over the reference copies of a mixture of pure almost power states along a unit purification θ of σ, dim H̃ = dim H; reason: the paper's T̃r(|ψ⟩⟨ψ|) with ψ ∈ |θ⟩^[⊗,2m,r]; mixtures included as in Lemma 1/Corollary 1; same object as the referenced Fact 1 and Lemma 6
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Lemma 5, p. 17

import Mathlib
import Definitions.hex_32.hex_4a.Def_QAlgorithms_Papers_Independent_Advance50_P30

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P30
open QAlgorithms.Papers.Independent.Gap48.P20 (Copies)
open QAlgorithms.Papers.Independent.Information100.P21 (Op Vec)
open scoped Matrix ComplexConjugate ComplexOrder

noncomputable section

namespace PbitQKD

attribute [local instance] Classical.decEq Classical.propDecidable

/-- **Lemma 5** (Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, p. 17,
Eq. (45)). Setting of Appendix C.1: single site `ℂ^I`, `d = |I|`; `Σ = Σ_{i=1}^t s_i L_i` with Hermitian
trace-orthonormal `L_i` (the decomposition `D`) and `S` the spectral measurement of `Σ`; `m = t·m'`.
The `2m`-site state `ϱ` is an almost power state along the single-site state `σ` with parameter `r`,
`2r ≤ m'`. Measure `L_i` spectrally on each site of the `i`-th group of `m'` sites (the first `m`
sites) and `Σ` spectrally on each of the next `m` sites; `⟨Σ⟩^{(m),ind}_{emp}` and
`⟨Σ⟩^{(m),dir}_{emp}` are `indirectMean` and `directMean`, and the probability is the Born law of this
one product measurement. With `h = ‖Σ‖_HS` and `e(δ, N, r, w) = chernoffError δ N r w`, for `δ > 0`:
if `h > 0`,
(a) `Pr(|dir − ind| > 2δ) ≤ t · e(δ/(h√t), m', r, d) + e(δ/h, m, r, d)`, and
(b) `Pr(|dir − ind| > 2δ) ≤ (t + 1) · e(δ/(h√t), m', r, d)`, and
(c) the comparison of the two bounds in (45),
`t · e(δ/(h√t), m', r, d) + e(δ/h, m, r, d) ≤ (t + 1) · e(δ/(h√t), m', r, d)`, whenever
`e(δ/(h√t), m', r, d) < 1` (it is false in general when this bound exceeds `1`);
if `h = 0` the probability is `0`. -/
theorem lemma_5 {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (t mp r : ℕ) (ht : 0 < t) (hmp : 0 < mp) (hr : 2 * r ≤ mp)
    (D : HSDecomposition I t) (S : Spectral I) (hS : S.operator = D.operator)
    (sigma : DensityState I) (rho : Op (Copies I (t * mp + t * mp)))
    (halong : AlmostAlong sigma (t * mp + t * mp) r rho)
    (delta : ℝ) (hdelta : 0 < delta) :
    (frobNorm D.operator = 0 →
      estimationEvent D S mp (t * mp) rho
        (fun out => |directMean S out - indirectMean D out| > 2 * delta) = 0) ∧
    (0 < frobNorm D.operator →
      estimationEvent D S mp (t * mp) rho
          (fun out => |directMean S out - indirectMean D out| > 2 * delta) ≤
        (t : ℝ) * chernoffError (delta / (frobNorm D.operator * Real.sqrt t)) mp r (Fintype.card I) +
          chernoffError (delta / frobNorm D.operator) (t * mp) r (Fintype.card I) ∧
      estimationEvent D S mp (t * mp) rho
          (fun out => |directMean S out - indirectMean D out| > 2 * delta) ≤
        ((t : ℝ) + 1) *
          chernoffError (delta / (frobNorm D.operator * Real.sqrt t)) mp r (Fintype.card I) ∧
      (chernoffError (delta / (frobNorm D.operator * Real.sqrt t)) mp r (Fintype.card I) < 1 →
        (t : ℝ) * chernoffError (delta / (frobNorm D.operator * Real.sqrt t)) mp r (Fintype.card I) +
            chernoffError (delta / frobNorm D.operator) (t * mp) r (Fintype.card I) ≤
          ((t : ℝ) + 1) *
            chernoffError (delta / (frobNorm D.operator * Real.sqrt t)) mp r (Fintype.card I))) := by sorry

end PbitQKD
