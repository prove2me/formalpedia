-- Prove2me | Theorems.hex_c0.hex_b8.Thm_SubsysComplexity_Moments_proposition_1
-- name    : SubsysComplexity.Moments.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:14.480624+00:00
-- url     : https://prove2.me/theorems/c0b87430-4111-59df-814f-ab6c505ce43c
-- title:
--   Proposition 1 — moments of the subsystem overlap under an approximate unitary design: $\mathbb E_\nu[(\operatorname{tr}\rho\sigma)^k]\le(1+\varepsilon)k!/D_A^k$
-- statement:
--   Let $\nu$ be a relative-error $\varepsilon$-approximate unitary $k$-design on $U(D)$, where the system is $\mathbb C^D=\mathbb C^{D_A}\otimes\mathbb C^{D_B}$, let $|\psi\rangle$ be a fixed pure state of the whole system, and let $\sigma$ be any fixed density matrix on $A$. For $U\sim\nu$ put $\rho=\operatorname{tr}_B(U|\psi\rangle\langle\psi|U^\dagger)$. Then
--   $$\mathbb E_{U\sim\nu}\big[(\operatorname{tr}\rho\sigma)^k\big]\le(1+\varepsilon)\,\frac{k!}{D_A^k}.$$
--
--   Combined with Markov's inequality and a count of the states preparable by small circuits, this moment bound is what yields the subsystem complexity lower bounds of the paper's Theorems 1 and 2: the reduced state of a random circuit is unlikely to be close to any fixed state.
--
--   Differences from the source:
--   - generalization: qubit subsystems: D_A = 2^{n_A}, D_B = 2^{n_B} (q = 2), A a subset of the n qubits → arbitrary finite bases ιA, ιB with D_A = card ιA, D_B = card ιB and the whole system indexed by ιA × ιB; reason: only the tensor structure C^D = C^{D_A} ⊗ C^{D_B} is used; the qubit case is ιA = (Fin n_A → Fin 2), ιB = (Fin n_B → Fin 2) after a fixed relabelling of qubits
--   - reading: Definition 1: 'such that for any ε > 0, both Φ_ν − (1−ε)Φ_H ⪰ 0 and (1+ε)Φ_H − Φ_ν ⪰ 0' → ε a fixed real parameter of IsRelErrDesign k ε ν (no sign condition); reason: read literally, 'for any ε > 0' would make every approximate design exact; Proposition 1 uses ε as the design's fixed accuracy. The two CP conditions force ε ≥ 0, so the only extra case covered is the exact design ε = 0
--   - encoding: Φ^{(k)}_ν(O) = ∫ dν U^{⊗k} O (U†)^{⊗k}; Φ ⪰ 0 means completely positive → entrywise Bochner integral over a probability measure ν on Matrix.unitaryGroup (ιA × ιB) ℂ (Borel); CP = id_r ⊗ Φ maps PSD to PSD for every r, ancilla written first; reason: the integrand is continuous on the compact group, so the entrywise integral is the operator integral; the order of tensor factors does not affect complete positivity
--   - encoding: tr(ρσ) → the real part (ρσ).trace.re; reason: tr(ρσ) is real for Hermitian ρ, σ; same values
-- source:
--   Y. Fan, N. Hunter-Jones, A. Karch, S. Mittal, Sharp Transitions for Subsystem Complexity, arXiv:2510.18832v2, p. 42, Proposition 1, Eq. (C.23) (proof pp. 44-45, Eq. (C.46))

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
import Definitions.hex_24.hex_77.Def_SubsysComplexity_Moments_Designs

noncomputable section

namespace SubsysComplexity.Moments

open Matrix MeasureTheory
open scoped Matrix ComplexOrder

/-- **Proposition 1** (arXiv:2510.18832v2, p. 42, Eq. (C.23)). Let `ν` be a relative-error
`ε`-approximate unitary `k`-design on `U(D)`, `D = D_A D_B`, let `|ψ⟩` be a fixed pure state on
`A ⊗ B` and `σ` any fixed state on `A`. With `ρ = tr_B(U|ψ⟩⟨ψ|U†)` and `U ∼ ν`,
`E_ν[(tr ρσ)^k] ≤ (1 + ε) k! / D_A^k`. -/
theorem proposition_1 {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ε : ℝ) (ν : Measure (Matrix.unitaryGroup (ιA × ιB) ℂ)) [IsProbabilityMeasure ν]
    (hν : IsRelErrDesign k ε ν)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂ν ≤
      (1 + ε) * (k.factorial : ℝ) / (Fintype.card ιA : ℝ) ^ k := by sorry

end SubsysComplexity.Moments
