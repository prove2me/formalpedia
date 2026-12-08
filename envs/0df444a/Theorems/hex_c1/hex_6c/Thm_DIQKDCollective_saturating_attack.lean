-- Prove2me | Theorems.hex_c1.hex_6c.Thm_DIQKDCollective_saturating_attack
-- name    : DIQKDCollective.saturating_attack
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:04.472413+00:00
-- url     : https://prove2.me/theorems/c16c21e5-d549-5128-af3e-95c36924740f
-- title:
--   Saturating attack, Eq. (4) — a two-qubit attack with CHSH value $S$ and QBER $Q$ attains $\chi(B_1:E)=h\big((1+C)/2\big)$, so the bound (3) is tight for every $Q$
-- statement:
--   Let $2\le S\le2\sqrt2$, $0\le Q\le1/2$ and $C=\sqrt{(S/2)^2-1}$. Eve sends the two-qubit Bell-diagonal state
--   $$\rho_{AB}(S)=\frac{1+C}2P_{\Phi^+}+\frac{1-C}2P_{\Phi^-}\qquad(4)$$
--   and keeps its purification $|\psi_\lambda\rangle$, $\lambda=((1+C)/2,0,(1-C)/2,0)$. The measurements are
--   * $B_1=\sigma_z$ and $B_2=\sigma_x$;
--   * $A_{1,2}=\frac1{\sqrt{1+C^2}}\sigma_z\pm\frac C{\sqrt{1+C^2}}\sigma_x$;
--   * $A_0$: $\sigma_z$ with probability $1-2Q$ and a fair random bit with probability $2Q$, i.e. the POVM $(1-2Q)\frac{I\pm\sigma_z}2+Q\,I$.
--
--   Then:
--   1. the state is a density operator, its reduction to $AB$ is (4), and all five measurements are valid POVMs;
--   2. every marginal is random: $\langle a_0\rangle=\langle a_1\rangle=\langle a_2\rangle=\langle b_1\rangle=\langle b_2\rangle=0$;
--   3. the CHSH value is $S$;
--   4. the QBER is $\mathrm{prob}(a_0\ne b_1)=Q$;
--   5. Eve's Holevo quantity on $B_1$, after symmetrization and also without it, equals $h((1+C)/2)=F(S)$. So the bound (3) is attained for every $Q$.
--
--   Differences from the source:
--   - reading: "an explicit attack which saturates it; this example clarifies why the bound (3) is independent of Q" → for every S ∈ [2, 2√2] and Q ∈ [0, 1/2], the attack has CHSH value S, QBER Q, and chiSym = h((1+C)/2) = F(S); the unsymmetrized Holevo quantity has the same value; reason: saturation is equality in (3) for every Q. S ∈ [2, 2√2] is where C is real and (4) is a state
--   - reading: A0 is "σz with probability 1 − 2Q and … a randomly chosen bit with probability 2Q" → the POVM A0(±) = (1 − 2Q)(I ± σz)/2 + Q·I; reason: this is the mixture of the σz measurement with a fair coin
--   - reading: the attack is a valid attack within the standing assumptions (random marginals ⟨a_i⟩ = ⟨b_j⟩ = 0, p. 2) → clauses 1–2: the state and the POVMs are valid and all marginals vanish; reason: the paper assumes random marginals throughout; the clauses check that the attack meets that assumption
--   - encoding: Eve holds a purification of ρ_AB(S) → |ψ_λ⟩ = Σ_k √λ_k |Bell_k⟩|k⟩ with λ = ((1+C)/2, 0, (1−C)/2, 0) on (ℂ²⊗ℂ²) ⊗ ℂ⁴; reason: the Holevo quantity does not depend on the purification chosen
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Saturating attack, Eq. (4) (p. 2)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Saturating attack**, Eq. (4) (p. 2). For `2 ≤ S ≤ 2√2` and `0 ≤ Q ≤ 1/2`, let
`C = √((S/2)² − 1)`. Eve sends `ρ_AB(S) = (1+C)/2 P_{Φ⁺} + (1−C)/2 P_{Φ⁻}` and keeps the
purification `|ψ_λ⟩` with `λ = ((1+C)/2, 0, (1−C)/2, 0)` (order `Φ⁺, Ψ⁻, Φ⁻, Ψ⁺`). The
measurements are `B₁ = σz`, `B₂ = σx`, `A_{1,2} = (σz ± C σx)/√(1+C²)`, and `A₀` is `σz` with
probability `1 − 2Q` and a fair random bit with probability `2Q` (the POVM
`(1−2Q)(I ± σz)/2 + Q·I`). Then: the state and the measurements are valid; every marginal is
random; the CHSH value is `S`; the QBER is `Q`; and Eve's Holevo quantity, symmetrized and
not, equals `h((1+C)/2) = F(S)`, so the bound (3) is attained for every `Q`. -/
theorem saturating_attack (S Q : ℝ) (hS₁ : 2 ≤ S) (hS₂ : S ≤ 2 * Real.sqrt 2)
    (hQ₁ : 0 ≤ Q) (hQ₂ : Q ≤ 1 / 2) :
    let C : ℝ := Real.sqrt ((S / 2) ^ 2 - 1)
    let lam : Fin 4 → ℝ := ![(1 + C) / 2, 0, (1 - C) / 2, 0]
    let ρABE := proj (purifBell lam)
    let ρAB := traceOutE ρABE
    let B₁ := ofObs σz
    let B₂ := ofObs σx
    let A₁ := ofObs ((((Real.sqrt (1 + C ^ 2))⁻¹ : ℝ) : ℂ) • σz +
      (((C / Real.sqrt (1 + C ^ 2)) : ℝ) : ℂ) • σx)
    let A₂ := ofObs ((((Real.sqrt (1 + C ^ 2))⁻¹ : ℝ) : ℂ) • σz -
      (((C / Real.sqrt (1 + C ^ 2)) : ℝ) : ℂ) • σx)
    let A₀ : POVM2 (Fin 2) := fun y =>
      (((1 - 2 * Q : ℝ)) : ℂ) • ofObs σz y + ((Q : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (IsDensity ρABE ∧
      ρAB = (((1 + C) / 2 : ℝ) : ℂ) • proj (bellVec 0) + (((1 - C) / 2 : ℝ) : ℂ) • proj (bellVec 2) ∧
      IsPOVM2 A₀ ∧ IsPOVM2 A₁ ∧ IsPOVM2 A₂ ∧ IsPOVM2 B₁ ∧ IsPOVM2 B₂) ∧
    (marginalA ρAB A₀ = 0 ∧ marginalA ρAB A₁ = 0 ∧ marginalA ρAB A₂ = 0 ∧
      marginalB ρAB B₁ = 0 ∧ marginalB ρAB B₂ = 0) ∧
    chsh ρAB A₁ A₂ B₁ B₂ = S ∧
    qber ρAB A₀ B₁ = Q ∧
    chiSym ρABE B₁ = WildeQIT.binaryEntropy ((1 + C) / 2) ∧
    chiSym ρABE B₁ = Fbound S ∧
    holevoChi ρABE B₁ = WildeQIT.binaryEntropy ((1 + C) / 2) := by sorry

end DIQKDCollective
