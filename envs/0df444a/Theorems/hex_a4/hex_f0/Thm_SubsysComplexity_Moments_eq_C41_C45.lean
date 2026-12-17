-- Prove2me | Theorems.hex_a4.hex_f0.Thm_SubsysComplexity_Moments_eq_C41_C45
-- name    : SubsysComplexity.Moments.eq_C41_C45
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:15.246761+00:00
-- url     : https://prove2.me/theorems/a4f090a0-e8bb-5607-bb6a-c9a7266e8a3b
-- title:
--   Eqs. (C.41)–(C.45) — design moments exceed Haar moments by at most a factor $\varepsilon$
-- statement:
--   Let $\nu$ be a relative-error $\varepsilon$-approximate unitary $k$-design on $U(D)$, $D=D_AD_B$, let $|\psi\rangle\in\mathbb C^{D_A}\otimes\mathbb C^{D_B}$ be a fixed unit vector, $\sigma$ a fixed density matrix on $A$, $\rho=\operatorname{tr}_B(U|\psi\rangle\langle\psi|U^\dagger)$, and $M=(\sigma\otimes I_B)^{\otimes k}$. Then
--   $$\mathbb E_\nu\big[(\operatorname{tr}\rho\sigma)^k\big]-\mathbb E_{\mu_H}\big[(\operatorname{tr}\rho\sigma)^k\big]=\operatorname{tr}\Big(\big(\Phi^{(k)}_\nu(|\psi\rangle\langle\psi|^{\otimes k})-\Phi^{(k)}_{\mu_H}(|\psi\rangle\langle\psi|^{\otimes k})\big)M\Big)\qquad\text{(C.41)}$$
--   and
--   $$\mathbb E_\nu\big[(\operatorname{tr}\rho\sigma)^k\big]-\mathbb E_{\mu_H}\big[(\operatorname{tr}\rho\sigma)^k\big]\le\varepsilon\,\mathbb E_{\mu_H}\big[(\operatorname{tr}\rho\sigma)^k\big].\qquad\text{(C.45)}$$
--
--   Together with the Haar bound (C.39) this gives Proposition 1.
--
--   Differences from the source:
--   - generalization: qubit subsystems: D_A = 2^{n_A}, D_B = 2^{n_B} (q = 2), A a subset of the n qubits → arbitrary finite bases ιA, ιB with D_A = card ιA, D_B = card ιB and the whole system indexed by ιA × ιB; reason: only the tensor structure C^D = C^{D_A} ⊗ C^{D_B} is used; the qubit case is ιA = (Fin n_A → Fin 2), ιB = (Fin n_B → Fin 2) after a fixed relabelling of qubits
--   - reading: Definition 1: 'such that for any ε > 0, both Φ_ν − (1−ε)Φ_H ⪰ 0 and (1+ε)Φ_H − Φ_ν ⪰ 0' → ε a fixed real parameter of IsRelErrDesign k ε ν (no sign condition); reason: read literally, 'for any ε > 0' would make every approximate design exact; Proposition 1 uses ε as the design's fixed accuracy. The two CP conditions force ε ≥ 0, so the only extra case covered is the exact design ε = 0
--   - encoding: Φ^{(k)}_ν(O) = ∫ dν U^{⊗k} O (U†)^{⊗k}; Φ ⪰ 0 means completely positive → entrywise Bochner integral over a probability measure ν on Matrix.unitaryGroup (ιA × ιB) ℂ (Borel); CP = id_r ⊗ Φ maps PSD to PSD for every r, ancilla written first; reason: the integrand is continuous on the compact group, so the entrywise integral is the operator integral; the order of tensor factors does not affect complete positivity
--   - encoding: tr((Φ_ν − Φ_H)(|ψ⟩⟨ψ|^{⊗k}) M) → its real part; reason: the operator is Hermitian and M is Hermitian, so the trace is real
--   - encoding: tr(ρσ) → the real part (ρσ).trace.re; reason: tr(ρσ) is real for Hermitian ρ, σ; same values
-- source:
--   Y. Fan, N. Hunter-Jones, A. Karch, S. Mittal, Sharp Transitions for Subsystem Complexity, arXiv:2510.18832v2, p. 44, Eqs. (C.40)-(C.45)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
import Definitions.hex_24.hex_77.Def_SubsysComplexity_Moments_Designs

noncomputable section

namespace SubsysComplexity.Moments

open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped Matrix ComplexOrder Kronecker

/-- **Eqs. (C.41)–(C.45)** (arXiv:2510.18832v2, p. 44): design versus Haar moments. Let `ν` be a
relative-error `ε`-approximate unitary `k`-design on `U(D)`, `D = D_A D_B`, `|ψ⟩` a fixed unit
vector on `A ⊗ B`, `σ` a fixed state on `A`, `ρ = tr_B(U|ψ⟩⟨ψ|U†)` and
`M = (σ ⊗ I_B)^{⊗k}`. Then
`E_ν[(tr ρσ)^k] − E_{µ_H}[(tr ρσ)^k] = tr((Φ^{(k)}_ν − Φ^{(k)}_{µ_H})(|ψ⟩⟨ψ|^{⊗k}) M)` (C.41) and
`E_ν[(tr ρσ)^k] − E_{µ_H}[(tr ρσ)^k] ≤ ε E_{µ_H}[(tr ρσ)^k]` (C.45). -/
theorem eq_C41_C45 {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ε : ℝ) (ν : Measure (Matrix.unitaryGroup (ιA × ιB) ℂ)) [IsProbabilityMeasure ν]
    (hν : IsRelErrDesign k ε ν)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    let Eν := ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂ν
    let EH := ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k
      ∂(haarU (ιA × ιB))
    let M := tensorPow k (σ ⊗ₖ (1 : Matrix ιB ιB ℂ))
    let P := tensorPow k (pureProj ψ)
    Eν - EH = ((kfoldChannel k ν P - kfoldChannel k (haarU (ιA × ιB)) P) * M).trace.re ∧
      Eν - EH ≤ ε * EH := by sorry

end SubsysComplexity.Moments
