-- Prove2me | Theorems.hex_d4.hex_9e.Thm_DupuisDecoupling_Locking_lemma_6_3
-- name    : DupuisDecoupling.Locking.lemma_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:03.986974+00:00
-- url     : https://prove2.me/theorems/d49e842b-5b74-5aba-999f-17aef80a6558
-- title:
--   Lemma 6.3 (corrected: $r\ge0$) — concentration of the locking deviation for one $(n,k)$-quasi-measurement
-- statement:
--   Let $\{|\psi_m\rangle\}_{m=1}^N$ be orthonormal in $CK$, $\rho^{MCK}=\frac1N\sum_m|m\rangle\langle m|^M\otimes\psi_m^{CK}$, and let $\mathcal M$ be an $(n,k)$-quasi-measurement (Definition 6.3). Let $U$ be Haar distributed on the unitary group of $CK$. Then for every $r\ge0$,
--   $$\Pr_U\Big\{\big\|\mathcal M(\operatorname{Tr}_K[U\cdot\rho^{MCK}])-\mathcal M(\pi^C)\otimes\rho^M\big\|_1\ge2^{\frac12\log k-\frac12\log|K|}+r\Big\}\le2e^{-N^2r^2/16k^2}.$$
--
--   Differences from the source:
--   - correction: r with no stated range → r ⩾ 0; reason: false for r < 0: with N = |C| = |K| = n = k = 1 and r = −10 the threshold 1 + r = −9 is exceeded by every U (probability 1), while 2e^{−100/16} ≈ 0.004; Theorem 3.9, which Lemma 6.3 applies, is stated for r ⩾ 0 in the decoupling chapter of this series
--   - reading: the vectors |ψ_x⟩ of Definition 6.3 → unit vectors (pure states); reason: kets denote pure states throughout the thesis (Notation, p. x); the nets of Lemma 6.4 and the complete measurements of Lemma 6.5 consist of unit vectors
--   - encoding: Pr_U over U^{CK} chosen according to the Haar measure → the published normalized Haar measure haarU on Matrix.unitaryGroup (C × K) ℂ, evaluated (as an outer measure) on the event; reason: the normalized Haar measure on U(CK); same probabilities
--   - encoding: messages m ∈ {1, …, N} → a finite type μ with N = |μ|; reason: relabelling; same instances
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 6.3, p. 92

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma 6.3** (p. 92), corrected: `r ⩾ 0`. Let `ρ^{MCK} = (1/N) Σ_m |m⟩⟨m| ⊗ ψ_m` for
orthonormal `|ψ_m⟩ ∈ CK` and let `M` be the `(n, k)`-quasi-measurement given by
`(|φ_x⟩)_{x=1}^n` (Definition 6.3). Then, for `U` Haar distributed on the unitary group of `CK`,
`Pr_U{‖M(Tr_K[U · ρ^{MCK}]) − M(π^C) ⊗ ρ^M‖₁ ⩾ 2^{½ log k − ½ log |K|} + r} ⩽ 2 e^{−N²r²/16k²}`. -/
theorem lemma_6_3 {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    {n : ℕ} (k : ℝ) (φ : Fin n → C → ℂ) (hφ : IsQuasiMeasurement k φ) (r : ℝ) (hr : 0 ≤ r) :
    QAdvFew.PoQOracle.Supplement.haarU (C × K)
        {U | (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + r ≤ lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights φ)}
      ≤ ENNReal.ofReal (2 * Real.exp (-((Fintype.card μ : ℝ) ^ 2 * r ^ 2) / (16 * k ^ 2))) := by sorry

end DupuisDecoupling.Locking
