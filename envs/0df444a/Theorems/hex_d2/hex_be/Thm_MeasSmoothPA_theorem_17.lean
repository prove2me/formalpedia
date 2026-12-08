-- Prove2me | Theorems.hex_d2.hex_be.Thm_MeasSmoothPA_theorem_17
-- name    : MeasSmoothPA.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:41.34828+00:00
-- url     : https://prove2.me/theorems/d2be5238-9466-54b5-a224-716c430068e8
-- title:
--   Theorem 17 (goal) — tightened one-shot decoupling for Hermitian $R_{AE}$ (118) and its smoothed form (119)
-- statement:
--   **Theorem 17 (Tightened one-shot decoupling).** Let $A=A_1A_2$ be a bipartite quantum system of dimension $|A|=|A_1||A_2|$. For any Hermitian operator $R_{AE}$, any state $\sigma_E$, and any unitary 2-design on $A$,
--   $$\mathbb E_{U_A}\Big\|\operatorname{Tr}_{A_2}[\mathcal U_A(R_{AE})]-\frac{\mathbb 1_{A_1}}{|A_1|}\otimes R_E\Big\|_+\le\frac12\sqrt{\frac{|A|(|A_1|^2-1)}{|A|^2-1}}\,\Big\|R_{AE}-\frac{\mathbb 1_A}{|A|}\otimes R_E\Big\|_{\mathbb 1_A\otimes\sigma_E}.\tag{118}$$
--   As a consequence, for any state $\rho_{AE}$ and any $\varepsilon\in[0,1)$,
--   $$\mathbb E_{U_A}\frac12\Big\|\operatorname{Tr}_{A_2}[\mathcal U_A(\rho_{AE})]-\frac{\mathbb 1_{A_1}}{|A_1|}\otimes\rho_E\Big\|_1\le\varepsilon+\frac12\sqrt{\frac{|A_1|}{|A_2|}Q_2^{\varepsilon,\mathbb M}(\rho_{AE}\|\mathbb 1_A\otimes\sigma_E)}\le\varepsilon+\frac12\sqrt{\frac{|A_1|}{|A_2|}(1-\varepsilon)Q_{\max}^{\varepsilon,\mathbb M}(\rho_{AE}\|\mathbb 1_A\otimes\sigma_E)}.\tag{119}$$
--
--   **Formalization Note** The design $\nu$ and the state $\sigma_E$ are fixed; the conclusion is (118) for every Hermitian $R_{AE}$ and (119) for every state $\rho_{AE}$ and $\varepsilon\in[0,1)$. $A=A_1A_2$ is indexed by $A_1\times A_2$, $R_E=\operatorname{Tr}_AR_{AE}$, $\rho_E=\operatorname{Tr}_A\rho_{AE}$.
--
--   Differences from the source:
--   - encoding: unitary 2-design (117): a probability distribution ν on the unitaries of A with 𝔼_ν U^{⊗2} M (U†)^{⊗2} = 𝔼_Haar U^{⊗2} M (U†)^{⊗2} for every M → IsUnitaryTwoDesign ν: a probability measure on Matrix.unitaryGroup A ℂ with entrywise equal second moments, Haar = published QAdvFew.PoQOracle.Supplement.haarU; reason: same definition; every Borel probability measure is allowed (Haar and finitely supported designs included)
--   - encoding: 𝔼_{U_A} over a unitary 2-design → lower Lebesgue integral ∫⁻ of ENNReal.ofReal(·) against the design ν; reason: the integrand is nonnegative and continuous on the compact unitary group, so this equals the Bochner integral and needs no integrability side condition
--   - encoding: the factor (|A_1|² − 1)/(|A|² − 1) at |A| = 1 (0/0) → real division with x/0 = 0; reason: at |A| = 1 both sides of (118) are 0 (the unitary is a phase and Tr_{A_2} 𝒰_A(R) = R = 𝟙/1 ⊗ R_E), so no instance changes (BRIEF.json pitfalls)
--   - encoding: real factor times a Bures seminorm that may be +∞ → product in ℝ≥0∞ (0 · ∞ = 0); reason: the factor is 0 only when |A_1| = 1 or |A| = 1, where the left side of (118) is 0
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Theorem 17, p. 32

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures
import Definitions.hex_3e.hex_12.Def_MeasSmoothPA_Decoupling

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Theorem 17** (Tightened one-shot decoupling; Regula–Tomamichel, arXiv:2603.04493v5,
Theorem 17, p. 32). Let `A = A_1 A_2` (indexed by `A_1 × A_2`, `|A| = |A_1||A_2|`), let `ν` be any
unitary 2-design on `A` (Eq. (117): a probability measure on the unitary group whose second moments
match the Haar measure) and `σ_E` any state.

(118) For any Hermitian `R_AE`,
`𝔼_{U_A} ‖Tr_{A_2}[𝒰_A(R_AE)] - 𝟙_{A_1}/|A_1| ⊗ R_E‖₊
  ≤ ½ √(|A|(|A_1|² - 1)/(|A|² - 1)) ‖R_AE - 𝟙_A/|A| ⊗ R_E‖_{𝟙_A ⊗ σ_E}`.

(119) For any state `ρ_AE` and any `ε ∈ [0, 1)`,
`𝔼_{U_A} ½‖Tr_{A_2}[𝒰_A(ρ_AE)] - 𝟙_{A_1}/|A_1| ⊗ ρ_E‖₁
  ≤ ε + ½ √(|A_1|/|A_2| Q_2^{ε,𝕄}(ρ_AE‖𝟙_A ⊗ σ_E))
  ≤ ε + ½ √(|A_1|/|A_2| (1 - ε) Q_max^{ε,𝕄}(ρ_AE‖𝟙_A ⊗ σ_E))`.

`𝔼_{U_A}` is the integral against `ν` (of a nonnegative continuous function, as a lower Lebesgue
integral in `[0, ∞]`); `R_E = Tr_A R_AE`. At `|A| = 1` the factor `(|A_1|² - 1)/(|A|² - 1)` is `0/0`,
read as `0` (both sides are then `0`). -/
theorem theorem_17 {A₁ A₂ E : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype E] [DecidableEq E]
    (ν : Measure (Matrix.unitaryGroup (A₁ × A₂) ℂ)) (hν : IsUnitaryTwoDesign ν)
    (σ : Matrix E E ℂ) (hσ : IsState σ) :
    (∀ R : Matrix ((A₁ × A₂) × E) ((A₁ × A₂) × E) ℂ, R.IsHermitian →
      ∫⁻ U, ENNReal.ofReal (plusNorm
          (ptraceA2 (unitaryAct (U : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) R) -
            ((Fintype.card A₁ : ℂ)⁻¹ • (1 : Matrix A₁ A₁ ℂ)) ⊗ₖ ptraceFst R)) ∂ν ≤
        ENNReal.ofReal ((1 / 2) * Real.sqrt ((Fintype.card (A₁ × A₂) : ℝ) *
            ((Fintype.card A₁ : ℝ) ^ 2 - 1) / ((Fintype.card (A₁ × A₂) : ℝ) ^ 2 - 1))) *
          buresNorm ((1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ⊗ₖ σ)
            (R - ((Fintype.card (A₁ × A₂) : ℂ)⁻¹ • (1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ)) ⊗ₖ
              ptraceFst R)) ∧
    (∀ ρ : Matrix ((A₁ × A₂) × E) ((A₁ × A₂) × E) ℂ, IsState ρ → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      ∫⁻ U, ENNReal.ofReal ((1 / 2) * traceNorm
          (ptraceA2 (unitaryAct (U : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ρ) -
            ((Fintype.card A₁ : ℂ)⁻¹ • (1 : Matrix A₁ A₁ ℂ)) ⊗ₖ ptraceFst ρ)) ∂ν ≤
        ENNReal.ofReal ε + ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal ((Fintype.card A₁ : ℝ) / (Fintype.card A₂ : ℝ)) *
            Q2εM ε ρ ((1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ⊗ₖ σ)) ^ (1 / 2 : ℝ) ∧
      ENNReal.ofReal ε + ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal ((Fintype.card A₁ : ℝ) / (Fintype.card A₂ : ℝ)) *
            Q2εM ε ρ ((1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ⊗ₖ σ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ε + ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal ((Fintype.card A₁ : ℝ) / (Fintype.card A₂ : ℝ)) *
            ENNReal.ofReal (1 - ε) *
            QmaxεM ε ρ ((1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ⊗ₖ σ)) ^ (1 / 2 : ℝ)) := by sorry

end MeasSmoothPA
