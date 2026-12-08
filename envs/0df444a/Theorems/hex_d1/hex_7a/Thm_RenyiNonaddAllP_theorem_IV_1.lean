-- Prove2me | Theorems.hex_d1.hex_7a.Thm_RenyiNonaddAllP_theorem_IV_1
-- name    : RenyiNonaddAllP.theorem_IV_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:59.755228+00:00
-- url     : https://prove2.me/theorems/d17a3401-921b-5cd3-8f3c-03adad353160
-- title:
--   Theorem IV.1: almost surely $\|(\Phi_n\otimes\overline\Phi_n)(\psi^+_n)-Z_{k,t}\|_\infty\to0$
-- statement:
--   Fix $k\ge2$ and suppose $d_n/(nk)\to t\in(k^{-2},1)$ (34), in the Section-III model. Almost surely
--   $$\Big\|(\Phi_n\otimes\overline\Phi_n)(\psi^+_n)-\Big(r_{k,t}\psi^+_k+(1-r_{k,t})\frac{I_{k^2}}{k^2}\Big)\Big\|_\infty\to0,\qquad(35)$$
--   $r_{k,t}=\frac{k^2(1-t)}{k^4t-2k^2t+1}$ (36).
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: r_{k,t} = k²(1−t)/(k⁴t − 2k²t + 1) = k²(1−t)/((k²−1)²t + 1 − t) (two printed forms) → only the first form (rkt); reason: the two denominators are equal polynomials
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Theorem IV.1, p. 8 (PDF 8)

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

/-- **Theorem IV.1** (Limit of the Bell output; arXiv:2607.15210v2, pp. 8-9). Fix `k ≥ 2` and
`d_n/(nk) → t ∈ (k⁻², 1)` (34), Section-III model. Almost surely
`‖(Φ_n ⊗ Φ̄_n)(ψ⁺_n) − (r_{k,t} ψ⁺_k + (1 − r_{k,t}) I_{k²}/k²)‖_∞ → 0` (35), with
`r_{k,t} = k²(1−t)/(k⁴t − 2k²t + 1)` (36). -/
theorem theorem_IV_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1)
    (M : HaarProjSeq Ω μ k t) (hind : M.Indep) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => SuperaddPerm.opNorm
        (QFairEx.kronMap (projChannel (M.P n ω)) (conjChan (projChannel (M.P n ω)))
          (SuperaddPerm.maxEnt (Fin n)) - Zkt k t))
      atTop (𝓝 0) := by sorry

end RenyiNonaddAllP
