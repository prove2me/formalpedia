-- Prove2me | Theorems.hex_b7.hex_77.Thm_RenyiNonaddAllP_corollary_IV_2
-- name    : RenyiNonaddAllP.corollary_IV_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:39.671698+00:00
-- url     : https://prove2.me/theorems/b777095c-5cfc-5b55-ad55-9d0fd6d7dc08
-- title:
--   Corollary IV.2: a.s. $\limsup_nS^{\min}_p(\Phi_n\otimes\overline\Phi_n)\le S_p(\lambda^{\mathrm{Bell}}_{k,t})$; $S_p(\lambda^{\mathrm{Bell}}_{k,t})=2\log k-A_p(t)/k^2+O(k^{-4})$
-- statement:
--   (43) For fixed $k\ge2$, $t\in(k^{-2},1)$ and $p>0$, in the Section-III model, almost surely $\limsup_nS^{\min}_p(\Phi_n\otimes\overline\Phi_n)\le S_p(\lambda^{\mathrm{Bell}}_{k,t})$. (44) For fixed $t\in(0,1)$ and $p>0$, as $k\to\infty$, $S_p(\lambda^{\mathrm{Bell}}_{k,t})=2\log k-\frac{A_p(t)}{k^2}+O_{p,t}(k^{-4})$, with $A_p(t)$ of (45).
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: S^min_p(Φ) = min_ρ S_p(Φ(ρ)) → Smin p Φ = sInf of S_p(Φ ρ) over density matrices ρ; reason: nonempty (input dimension ≥ 1), bounded below by 0, attained by compactness; inf = min
--   - encoding: limsup_n S^min_p(Φ_n ⊗ Φ̄_n) ≤ S_p(λ^Bell_{k,t}) → ∀ ε > 0, eventually S^min_p(Φ_n ⊗ Φ̄_n) < S_p(λ^Bell_{k,t}) + ε; reason: the definition of limsup ≤ c, avoiding Lean's junk value of a real limsup
--   - encoding: S_p(λ^Bell_{k,t}) for all k (β_{k,t} < 0 when k²t < 1) → renyiM p of the multiset (α, β × (k²−1)) with Real.rpow/negMulLog on every real; reason: the O(k^{-4}) clause is eventual in k, where β_{k,t} > 0
--   - encoding: O_{p,t}(k^{-4}) as k → ∞ with the other parameters fixed → Asymptotics.IsLittleO/IsBigO along atTop over k : ℕ against k ↦ (k:ℝ)^e (Real.rpow), inside ∀ over the fixed parameters; reason: standard Lean rendering; constants may depend on the fixed parameters, as in the source (subscripts p, r, t)
--   - encoding: probability space (unspecified) → probability spaces Ω : Type (universe 0) quantified inside the statement; reason: the statement concerns laws of random matrices, which are realized on Type-valued spaces
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Corollary IV.2, p. 9 (PDF 9)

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

/-- **Corollary IV.2** (arXiv:2607.15210v2, p. 9). (43): for fixed `k ≥ 2`, `t ∈ (k⁻², 1)`, `p > 0`,
in the Section-III model, almost surely `limsup_n S^min_p(Φ_n ⊗ Φ̄_n) ≤ S_p(λ^Bell_{k,t})`
(stated as: for every `ε > 0`, eventually `S^min_p(Φ_n ⊗ Φ̄_n) < S_p(λ^Bell_{k,t}) + ε`).
(44): for fixed `t ∈ (0,1)`, `p > 0`, `S_p(λ^Bell_{k,t}) = 2 log k − A_p(t)/k² + O(k⁻⁴)`. -/
theorem corollary_IV_2 :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (k : ℕ) (_ : 2 ≤ k) (t : ℝ) (_ : 1 / (k : ℝ) ^ 2 < t) (_ : t < 1)
        (M : HaarProjSeq Ω μ k t), M.Indep → ∀ p : ℝ, 0 < p →
        ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
          Smin p (QFairEx.kronMap (projChannel (M.P n ω)) (conjChan (projChannel (M.P n ω)))) <
            renyiM p (lamBell k t) + ε) ∧
    (∀ t : ℝ, 0 < t → t < 1 → ∀ p : ℝ, 0 < p →
      (fun k : ℕ => renyiM p (lamBell k t) - (2 * Real.log (k : ℝ) - Ap p t / (k : ℝ) ^ 2))
        =O[atTop] (fun k : ℕ => (k : ℝ) ^ (-4 : ℝ))) := by sorry

end RenyiNonaddAllP
