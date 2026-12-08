-- Prove2me | Theorems.hex_4d.hex_03.Thm_RenyiNonaddAllP_corollary_III_2
-- name    : RenyiNonaddAllP.corollary_III_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:44.537134+00:00
-- url     : https://prove2.me/theorems/4d033a8b-3977-55cd-aee1-0df8a23c8650
-- title:
--   Corollary III.2: a.s. $\lim_nS^{\min}_p(\Phi_n)=\min_{K_{k,t}}S_p$; $\min_{K_{k,t}}S_p=\log k-\frac{2p(1-t)}{tk^2}+o(k^{-2})$
-- statement:
--   (25) In the Section-III setting ($k\ge2$, $t\in(1/k^2,1)$, independent Haar-random projections with $d_n/(kn)\to t$), for every fixed $p\in(0,\infty)$, almost surely $\lim_nS^{\min}_p(\Phi_n)=\min_{\sigma\in K_{k,t}}S_p(\sigma)$. (26) For fixed $t\in(0,1)$ and $p\in(0,\infty)$, as $k\to\infty$, $\min_{\sigma\in K_{k,t}}S_p(\sigma)=\log k-\frac{2p(1-t)}{tk^2}+o(k^{-2})$.
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: S^min_p(Φ) = min_ρ S_p(Φ(ρ)) → Smin p Φ = sInf of S_p(Φ ρ) over density matrices ρ; reason: nonempty (input dimension ≥ 1), bounded below by 0, attained by compactness; inf = min
--   - encoding: min_{σ ∈ K_{k,t}} (a minimum) → sInf of the image (minK / sInf); reason: the set is compact and nonempty for 0 < t < 1 and the function is continuous, so the infimum is the attained minimum; values are bounded below by 0
--   - encoding: Λ_{k,t} = {u/Σu : u ∈ D_{k,t}} → Lam k t requires Σ_i u_i > 0; reason: the quotient is undefined at Σu = 0; for t > 1/k² no u ∈ D_{k,t} has Σu = 0, so nothing is removed in the paper's range; asymptotic statements only see large k
--   - encoding: o(k^{-2}) as k → ∞ with the other parameters fixed → Asymptotics.IsLittleO/IsBigO along atTop over k : ℕ against k ↦ (k:ℝ)^e (Real.rpow), inside ∀ over the fixed parameters; reason: standard Lean rendering; constants may depend on the fixed parameters, as in the source (subscripts p, r, t)
--   - encoding: probability space (unspecified) → probability spaces Ω : Type (universe 0) quantified inside the statement; reason: the statement concerns laws of random matrices, which are realized on Type-valued spaces
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Corollary III.2, p. 7 (PDF 7)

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

/-- **Corollary III.2** (arXiv:2607.15210v2, p. 7). (25): in the Section-III setting, for every
`p ∈ (0,∞)`, almost surely `S^min_p(Φ_n) → min_{σ ∈ K_{k,t}} S_p(σ)`. (26): for fixed `t ∈ (0,1)`,
`p ∈ (0,∞)`, `min_{σ ∈ K_{k,t}} S_p(σ) = log k − 2p(1−t)/(tk²) + o(k⁻²)` as `k → ∞`. -/
theorem corollary_III_2 :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (k : ℕ) (_ : 2 ≤ k) (t : ℝ) (_ : 1 / (k : ℝ) ^ 2 < t) (_ : t < 1)
        (M : HaarProjSeq Ω μ k t), M.Indep → ∀ p : ℝ, 0 < p →
        ∀ᵐ ω ∂μ, Tendsto (fun n => Smin p (projChannel (M.P n ω))) atTop (𝓝 (minK p k t))) ∧
    (∀ t : ℝ, 0 < t → t < 1 → ∀ p : ℝ, 0 < p →
      (fun k : ℕ => minK p k t - (Real.log (k : ℝ) - 2 * p * (1 - t) / (t * (k : ℝ) ^ 2)))
        =o[atTop] (fun k : ℕ => (k : ℝ) ^ (-2 : ℝ))) := by sorry

end RenyiNonaddAllP
