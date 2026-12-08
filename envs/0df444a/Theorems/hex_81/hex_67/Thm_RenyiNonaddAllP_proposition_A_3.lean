-- Prove2me | Theorems.hex_81.hex_67.Thm_RenyiNonaddAllP_proposition_A_3
-- name    : RenyiNonaddAllP.proposition_A_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:16.656108+00:00
-- url     : https://prove2.me/theorems/8167c570-c63b-5460-a092-0455b2b72a51
-- title:
--   Proposition A.3: a.s. $\frac1n\operatorname{Tr}(J^{(n)}_{ij}J^{(n)}_{qp})\to-c_0\delta_{ij}\delta_{pq}-c_1\delta_{ip}\delta_{jq}$
-- statement:
--   Under the assumptions of Theorem IV.1 ($k\ge2$, $d_n/(nk)\to t\in(k^{-2},1)$, Section-III model), with $J_n=\sum_{i,j}J^{(n)}_{ij}\otimes|i\rangle\langle j|$ the normalized Choi matrix (37), almost surely, for all $i,j,p,q$,
--   $$\frac1n\operatorname{Tr}\big(J^{(n)}_{ij}J^{(n)}_{qp}\big)\to-c_0\delta_{ij}\delta_{pq}-c_1\delta_{ip}\delta_{jq},\qquad(100)$$
--   $c_0,c_1$ as in (95).
--
--   Differences from the source:
--   - encoding: for each n, P_n an independent Haar-distributed projection of rank d_n on C^n ⊗ C^k (P = U P_0 U*, U Haar), d_n/(kn) → t → HaarProjSeq Ω μ k t (P n : Ω → Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ measurable, law = push-forward of the normalized Haar measure haarU under U ↦ U P₀ U* for some rank-d_n projection P₀, 1 ≤ d_n ≤ nk for n ≥ 1, d_n/(kn) → t) with M.Indep (iIndepFun), quantified over every probability space; reason: the law of U P₀ U* does not depend on P₀, so "some P₀" equals "a fixed P₀"; quantifying over every model is the paper's "almost surely" for any realization of the sequence; n = 0 (the zero space) carries no condition and does not affect limits
--   - encoding: Φ_n(ρ) = Tr_A[P_n(P_{A,n}^{-1/2} ρ^T P_{A,n}^{-1/2} ⊗ I_k)], considered for n such that P_{A,n} is invertible → projChannel (P n ω) for every n, with P_A^{-1/2} := spectral calculus of x ↦ (√x)⁻¹ (eigenvalue 0 ↦ 0); reason: by Lemma II.2 and t > 1/k², almost surely P_{A,n} is invertible for all large n, where the two definitions agree; limits in n are unaffected
--   - encoding: real limits of (1/n) Tr(J_ij J_qp) → limits in ℂ; reason: the traces are complex in general; the limit values are real
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Proposition A.3, p. 17 (PDF 17)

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

/-- **Proposition A.3** (Second moments after local normalization; arXiv:2607.15210v2, p. 17). Under
the assumptions of Theorem IV.1, almost surely, for all `i, j, p, q`,
`(1/n) Tr(J^{(n)}_{ij} J^{(n)}_{qp}) → −c₀ δ_{ij} δ_{pq} − c₁ δ_{ip} δ_{jq}` (100). -/
theorem proposition_A_3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht1 : 1 / (k : ℝ) ^ 2 < t) (ht2 : t < 1)
    (M : HaarProjSeq Ω μ k t) (hind : M.Indep) :
    ∀ᵐ ω ∂μ, ∀ i j p q : Fin k,
      Tendsto (fun n : ℕ => ((n : ℂ))⁻¹ *
          (block (normChoi (M.P n ω)) i j * block (normChoi (M.P n ω)) q p).trace) atTop
        (𝓝 (-((c0 k t : ℝ) : ℂ) * (if i = j ∧ p = q then 1 else 0)
          - ((c1 k t : ℝ) : ℂ) * (if i = p ∧ j = q then 1 else 0))) := by sorry

end RenyiNonaddAllP
