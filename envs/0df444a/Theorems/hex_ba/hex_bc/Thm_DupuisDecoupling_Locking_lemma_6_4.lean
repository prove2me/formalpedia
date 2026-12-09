-- Prove2me | Theorems.hex_ba.hex_bc.Thm_DupuisDecoupling_Locking_lemma_6_4
-- name    : DupuisDecoupling.Locking.lemma_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:03.997822+00:00
-- url     : https://prove2.me/theorems/babc0e23-4fb8-58ab-b491-72234bb60c44
-- title:
--   Lemma 6.4 (corrected: $r\ge0$) — union bound over sequences from an $\varepsilon$-net, and existence of a good $U$
-- statement:
--   Let $\{|\psi_m\rangle\}_{m=1}^N$ be orthonormal in $CK$ and $\rho^{MCK}=\frac1N\sum_m|m\rangle\langle m|\otimes\psi_m$. Let $\varepsilon>0$, $r\ge0$, and let $\mathfrak N$ be an $\varepsilon$-net of pure states of $C$ (Definition I.1) with $|\mathfrak N|\le(5/\varepsilon)^{2|C|}$. Let $\mathfrak Q\subseteq\mathfrak N^n$ be the set of all sequences $q=(|\varphi_x\rangle)_{x=1}^n$ of elements of $\mathfrak N$ that are $\varepsilon$-close to an $(n,k)$-quasi-measurement, and let $\mathcal M_q(\sigma)=\frac{|C|}{n}\sum_x|x\rangle\langle\varphi_x|\sigma|\varphi_x\rangle\langle x|$. Write $\Delta_q(U)=\|\mathcal M_q(\operatorname{Tr}_K[U\cdot\rho^{MCK}])-\mathcal M_q(\pi^C)\otimes\rho^M\|_1$ and $t=2^{\frac12\log k-\frac12\log|K|}+2\varepsilon+r$. Then, for $U$ Haar distributed on the unitary group of $CK$,
--   $$\Pr_U\{\exists q\in\mathfrak Q:\Delta_q(U)\ge t\}\le2e^{2n\ln(5/\varepsilon)|C|-N^2r^2/16k^2},$$
--   and, if $2n\ln(5/\varepsilon)|C|-N^2r^2/16k^2<-\ln2$, there exists a unitary $U$ with $\Delta_q(U)<t$ for all $q\in\mathfrak Q$.
--
--   Differences from the source:
--   - correction: r with no stated range → r ⩾ 0; reason: false for r < 0: with N = |C| = |K| = n = k = ε = 1, 𝔑 the seven 7th roots of unity (a 1-net of ℂ¹, 7 ⩽ 25) and r = −10, every U lies in the event (probability 1) while 2e^{2 ln 5 − 100/16} ≈ 0.10, and no U has Δ_q(U) < −7; Theorem 3.9, which Lemma 6.3 applies, is stated for r ⩾ 0 in the decoupling chapter of this series
--   - reading: "there exists a U such that all q ∈ Q satisfy the above inequality" → ∃ U with Δ_q(U) < t for every q ∈ Q; reason: the conclusion is the complement of the event bounded in the first clause (probability < 1 leaves a good U); the displayed ⩾ describes the bad U
--   - correction: ε-closeness defined with M(σ) = (|A|/n) Σ_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x| (p. 94) → an (n, k)-quasi-measurement in the sense of Definition 6.3, with |C|/n; reason: typo: A is not a system of the chapter; Definition 6.3 and M_q (same page) use |C|/n
--   - reading: ε with no stated range → 0 < ε; reason: ε-nets and ln(5/ε) need ε > 0
--   - reading: the vectors |ψ_x⟩ of Definition 6.3 → unit vectors (pure states); reason: kets denote pure states throughout the thesis (Notation, p. x); the nets of Lemma 6.4 and the complete measurements of Lemma 6.5 consist of unit vectors
--   - encoding: Pr_U over U^{CK} chosen according to the Haar measure → the published normalized Haar measure haarU on Matrix.unitaryGroup (C × K) ℂ, evaluated (as an outer measure) on the event; reason: the normalized Haar measure on U(CK); same probabilities
--   - encoding: messages m ∈ {1, …, N} → a finite type μ with N = |μ|; reason: relabelling; same instances
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 6.4, p. 94

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma 6.4** (p. 94), corrected: `r ⩾ 0`. Let `𝔑` be an `ε`-net of pure states of `C`
(Definition I.1) with `|𝔑| ⩽ (5/ε)^{2|C|}` (p. 94), and let `𝔔 ⊆ 𝔑ⁿ` be the set of all sequences
`q` of `n` elements of `𝔑` that are `ε`-close to an `(n, k)`-quasi-measurement, with
`M_q(σ) = (|C|/n) Σ_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|`. Then, for `U` Haar distributed on the unitary group of
`CK`,
`Pr_U{∃ q ∈ 𝔔 : ‖M_q(Tr_K[U · ρ^{MCK}]) − M_q(π^C) ⊗ ρ^M‖₁ ⩾ 2^{½ log k − ½ log |K|} + 2ε + r}
  ⩽ 2 e^{2n ln(5/ε)|C| − N²r²/16k²}`,
and, if `2n ln(5/ε)|C| − N²r²/16k² < −ln 2`, there is a unitary `U` for which every `q ∈ 𝔔` has
`‖M_q(Tr_K[U · ρ^{MCK}]) − M_q(π^C) ⊗ ρ^M‖₁ < 2^{½ log k − ½ log |K|} + 2ε + r`. -/
theorem lemma_6_4 {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    (n : ℕ) (k ε r : ℝ) (hε : 0 < ε) (hr : 0 ≤ r)
    (𝔑 : Finset (C → ℂ)) (h𝔑 : IsEpsNet ε (𝔑 : Set (C → ℂ)))
    (h𝔑card : (𝔑.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card C)) :
    QAdvFew.PoQOracle.Supplement.haarU (C × K)
        {U | ∃ q : Fin n → C → ℂ, (∀ x, q x ∈ 𝔑) ∧ IsEpsCloseToQuasi ε k q ∧
          (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + 2 * ε + r ≤ lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights q)}
      ≤ ENNReal.ofReal (2 * Real.exp (2 * n * Real.log (5 / ε) * Fintype.card C -
          (Fintype.card μ : ℝ) ^ 2 * r ^ 2 / (16 * k ^ 2))) ∧
    (2 * n * Real.log (5 / ε) * Fintype.card C - (Fintype.card μ : ℝ) ^ 2 * r ^ 2 / (16 * k ^ 2)
        < -Real.log 2 →
      ∃ U : Matrix.unitaryGroup (C × K) ℂ, ∀ q : Fin n → C → ℂ, (∀ x, q x ∈ 𝔑) →
        IsEpsCloseToQuasi ε k q →
          lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights q) <
            (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + 2 * ε + r) := by sorry

end DupuisDecoupling.Locking
