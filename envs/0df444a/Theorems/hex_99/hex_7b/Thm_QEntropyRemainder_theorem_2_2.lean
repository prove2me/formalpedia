-- Prove2me | Theorems.hex_99.hex_7b.Thm_QEntropyRemainder_theorem_2_2
-- name    : QEntropyRemainder.theorem_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:13.808915+00:00
-- url     : https://prove2.me/theorems/997b0661-f756-506a-9a19-d33ef97fda51
-- title:
--   Theorem 2.2 (Relative entropy monotonicity bound) — remainder term (2.13) for $D(\rho_{12}\|\sigma_{12})-D(\rho_1\|\sigma_1)$ and equality condition (2.14)
-- statement:
--   Let $\rho_{12},\sigma_{12}$ be density matrices on $\mathcal H_1\otimes\mathcal H_2$ with $\sigma_{12}$ positive definite and $\rho_1=\operatorname{Tr}_2\rho_{12}$ positive definite; let $\sigma_1=\operatorname{Tr}_2\sigma_{12}$ and
--   $$E=\exp\Big(\tfrac12\ln\sigma_{12}-\tfrac12\ln\sigma_1\otimes I_2+\tfrac12\ln\rho_1\otimes I_2\Big).$$
--   1. $D(\rho_{12}\|\sigma_{12})-D(\rho_1\|\sigma_1)\ \ge\ \operatorname{Tr}\big[(\sqrt{\rho_{12}}-E)^2\big]$. (2.13)
--   2. If moreover $\rho_{12}$ is positive definite, then $D(\rho_{12}\|\sigma_{12})=D(\rho_1\|\sigma_1)$ (equality in (2.11)) if and only if
--   $$\ln\rho_{12}-\ln\sigma_{12}=\ln\rho_1\otimes I_2-\ln\sigma_1\otimes I_2.\qquad(2.14)$$
--
--   Differences from the source:
--   - reading: density matrices on Hilbert spaces H1, H2, … (dimension not stated) → matrices over finite index types (finite-dimensional spaces); reason: the paper works with density matrices, matrix logarithms and Golden–Thompson throughout and its Example is N-dimensional; it states no trace-class or finite-entropy hypothesis that an infinite-dimensional reading would need
--   - reading: ln σ12, ln σ1, ln ρ1 in (2.13) and ln ρ12 in (2.14), invertibility not stated → σ12 and ρ1 positive definite throughout; ρ12 positive definite in clause 2; reason: the formulas take these logarithms; σ1 is then positive definite as a partial trace of σ12
--   - generalization: (2.13) for states whose logarithms appear (ρ12 invertible: the proof uses H = −ln ρ12) → (2.13) for every density matrix ρ12 with ρ1 positive definite; reason: D(ρ12‖σ12) is finite for σ12 positive definite and both sides are continuous in ρ12; invertible ρ12 is a special case
--   - reading: ln σ1, ln ρ1 inside exp{…} in (2.13) ('we omit the ⊗I2') → ln σ1 ⊗ I2 and ln ρ1 ⊗ I2; reason: the paper's stated convention (p. 5)
--   - reading: 'equality in (2.11)' → D(ρ12‖σ12) = D(ρ1‖σ1); reason: (2.11) is D(ρ12‖σ12) ≥ D(ρ1‖σ1)
--   - encoding: D possibly +∞ → real-valued D; reason: σ12 (hence σ1) positive definite makes every D finite
--   - encoding: Tr[√ρ12 − E]² (a real number) → real part of trace((√ρ12 − E)^2); reason: √ρ12 − E is Hermitian, so the trace of its square is real; same value
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Theorem 2.2, p. 4

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker

namespace QEntropyRemainder

open QAlgorithms (IsDensityMatrix)

/-- **Theorem 2.2 (Relative entropy monotonicity bound)** (arXiv:1402.3840v2, p. 4).
Let `ρ₁₂`, `σ₁₂` be density matrices on `H₁ ⊗ H₂` with `σ₁₂` positive definite and
`ρ₁ = Tr₂ ρ₁₂` positive definite; `σ₁ = Tr₂ σ₁₂`. Let
`E = exp(½ ln σ₁₂ − ½ ln σ₁ ⊗ I₂ + ½ ln ρ₁ ⊗ I₂)`. Then
(i) `D(ρ₁₂‖σ₁₂) − D(ρ₁‖σ₁) ≥ Tr[(√ρ₁₂ − E)²]`   (2.13);
(ii) if moreover `ρ₁₂` is positive definite, `D(ρ₁₂‖σ₁₂) = D(ρ₁‖σ₁)` (equality in (2.11)) iff
`ln ρ₁₂ − ln σ₁₂ = ln ρ₁ ⊗ I₂ − ln σ₁ ⊗ I₂`   (2.14). -/
theorem theorem_2_2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hσpd : σ.PosDef) (hρ₁pd : (ptrace2 ρ).PosDef) :
    relEntropy ρ σ - relEntropy (ptrace2 ρ) (ptrace2 σ) ≥
        ((msqrt ρ - mexp ((1 / 2 : ℂ) • mlog σ - (1 / 2 : ℂ) • (mlog (ptrace2 σ) ⊗ₖ (1 : Matrix κ κ ℂ))
          + (1 / 2 : ℂ) • (mlog (ptrace2 ρ) ⊗ₖ (1 : Matrix κ κ ℂ)))) ^ 2).trace.re ∧
      (ρ.PosDef →
        (relEntropy ρ σ = relEntropy (ptrace2 ρ) (ptrace2 σ) ↔
          mlog ρ - mlog σ = mlog (ptrace2 ρ) ⊗ₖ (1 : Matrix κ κ ℂ)
            - mlog (ptrace2 σ) ⊗ₖ (1 : Matrix κ κ ℂ))) := by sorry

end QEntropyRemainder
