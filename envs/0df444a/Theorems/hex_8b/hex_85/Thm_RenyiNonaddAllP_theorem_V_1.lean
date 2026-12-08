-- Prove2me | Theorems.hex_8b.hex_85.Thm_RenyiNonaddAllP_theorem_V_1
-- name    : RenyiNonaddAllP.theorem_V_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:59.997488+00:00
-- url     : https://prove2.me/theorems/8b859fdf-5cbb-5588-be28-d5e271252b50
-- title:
--   Theorem V.1: single-output and Bell-output asymptotics after antisymmetric postprocessing
-- statement:
--   Fix an integer $r\ge1$, $t\in(0,1)$, $p\in(0,\infty)$, and put $\gamma=(1-t)/t$, $D_{k,r}=\binom kr$. There are numbers $L_1(k),L_2(k)$ such that for every $k\ge r$ with $k^2t>1$ and every Section-III model with this $k$ and $t$ (independent Haar-random projections $P_n$ of ranks $d_n$ on $\mathbb C^n\otimes\mathbb C^k$, $d_n/(kn)\to t$), almost surely
--   $$\lim_n S^{\min}_p(\Theta_n)=L_1(k),\qquad \lim_nS_p\big((\Theta_n\otimes\overline\Theta_n)(\psi^+_n)\big)=L_2(k),$$
--   with $\Theta_n=\mathcal E_{k,r}\circ\Phi_n$, and as $k\to\infty$
--   $$L_1(k)=\log D_{k,r}-\frac{2p\gamma}{rk^2}+o(k^{-2}),\quad(51)\qquad L_2(k)=2\log D_{k,r}-\frac{B_{p,r}(\gamma)}{k^2}+o(k^{-2}),\quad(52)$$
--   with $B_{p,r}$ of (53) and its continuous extension (54) at $p=1$.
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: E_{k,r} : M_k → B(A^asym_{k,r}), dim A^asym = C(k,r) → antisymChannel k r X = (k/C(k,r)) Π (X ⊗ I^{⊗(r−1)}) Π as a k^r × k^r matrix on (C^k)^{⊗r} (indices Fin r → Fin k), supported on A^asym; reason: the source identifies B(A_ℓ) with operators Y = Π Y Π (Appendix B, p. 20); the extra eigenvalues are 0 and contribute nothing to S_p for p > 0
--   - encoding: S^min_p(Φ) = min_ρ S_p(Φ(ρ)) → Smin p Φ = sInf of S_p(Φ ρ) over density matrices ρ; reason: nonempty (input dimension ≥ 1), bounded below by 0, attained by compactness; inf = min
--   - encoding: o(k^{-2}) as k → ∞ with the other parameters fixed → Asymptotics.IsLittleO/IsBigO along atTop over k : ℕ against k ↦ (k:ℝ)^e (Real.rpow), inside ∀ over the fixed parameters; reason: standard Lean rendering; constants may depend on the fixed parameters, as in the source (subscripts p, r, t)
--   - reading: the limits below exist almost surely, and as k → ∞ [they equal …] → ∃ L₁ L₂ : ℕ → ℝ (deterministic) such that for every admissible k and every model the a.s. limits are L₁ k, L₂ k, and L₁, L₂ have the asymptotics (51)-(52); reason: the source treats the limits as deterministic functions of k (they are min_{K_{k,t}} S_p ∘ E_{k,r} and S_p((E⊗Ē)(Z_{k,t})), p. 11)
--   - encoding: probability space (unspecified) → probability spaces Ω : Type (universe 0) quantified inside the statement; reason: the statement concerns laws of random matrices, which are realized on Type-valued spaces
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Theorem V.1, p. 10 (PDF 10)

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

/-- **Theorem V.1** (Single-output and Bell-output asymptotics; arXiv:2607.15210v2, p. 10). Fix
`r ≥ 1`, `t ∈ (0,1)`, `p ∈ (0,∞)`, `γ = (1−t)/t`. There are deterministic `L₁(k)`, `L₂(k)` such that,
for every `k ≥ r` with `k²t > 1` and every Section-III model (independent Haar-random projections
`P_n` of ranks `d_n` on `ℂⁿ ⊗ ℂᵏ`, `d_n/(kn) → t`), almost surely
`S^min_p(Θ_n) → L₁(k)` and `S_p((Θ_n ⊗ Θ̄_n)(ψ⁺_n)) → L₂(k)` (`Θ_n = E_{k,r} ∘ Φ_n`), and as `k → ∞`
`L₁(k) = log C(k,r) − 2pγ/(rk²) + o(k⁻²)` (51), `L₂(k) = 2 log C(k,r) − B_{p,r}(γ)/k² + o(k⁻²)` (52). -/
theorem theorem_V_1 (r : ℕ) (hr : 1 ≤ r) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (p : ℝ) (hp : 0 < p) :
    ∃ L₁ L₂ : ℕ → ℝ,
      (∀ k : ℕ, r ≤ k → 1 < (k : ℝ) ^ 2 * t →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (M : HaarProjSeq Ω μ k t), M.Indep →
          ∀ᵐ ω ∂μ,
            Tendsto (fun n => Smin p (Theta k r (M.P n ω))) atTop (𝓝 (L₁ k)) ∧
            Tendsto (fun n => renyi p (QFairEx.kronMap (Theta k r (M.P n ω))
                (conjChan (Theta k r (M.P n ω))) (SuperaddPerm.maxEnt (Fin n))))
              atTop (𝓝 (L₂ k))) ∧
      (fun k : ℕ => L₁ k - (Real.log (k.choose r : ℝ)
          - 2 * p * ((1 - t) / t) / ((r : ℝ) * (k : ℝ) ^ 2)))
        =o[atTop] (fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) ∧
      (fun k : ℕ => L₂ k - (2 * Real.log (k.choose r : ℝ)
          - Bpr p r ((1 - t) / t) / (k : ℝ) ^ 2))
        =o[atTop] (fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) := by sorry

end RenyiNonaddAllP
