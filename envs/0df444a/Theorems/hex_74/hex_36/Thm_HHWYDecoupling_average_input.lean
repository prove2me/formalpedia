-- Prove2me | Theorems.hex_74.hex_36.Thm_HHWYDecoupling_average_input
-- name    : HHWYDecoupling.average_input
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:28.755027+00:00
-- url     : https://prove2.me/theorems/7436c90f-c19e-51f1-831e-effd7406ebc1
-- title:
--   Average input of the random codes (Sec. 4) — the expected code input is the normalized $\Pi_\delta^{A'}(\phi^{A'})^{\otimes n}\Pi_\delta^{A'}$, which tends to $(\phi^{A'})^{\otimes n}$
-- statement:
--   Let $|\phi\rangle^{AA'}$ be a unit vector, a purification of the channel input $\phi^{A'}=\mathrm{Tr}_A\phi^{AA'}$, and let $\Pi_\delta^A$, $\Pi_\delta^{A'}$ be the $\delta$-typical projections of $(\phi^A)^{\otimes n}$ and $(\phi^{A'})^{\otimes n}$.
--
--   **(i)** Let $\delta>0$, $n\ge1$, and let the typical subspace $A_\delta=\mathrm{range}\,\Pi_\delta^A$ be nonzero, given by an isometry $J:\mathbb C^t\to A^n$ with $JJ^\dagger=\Pi_\delta^A$, $t\ge1$. Let $R\subseteq A_\delta$ be a subspace with projection $P$ of rank $r\ge1$, $U$ Haar on the unitary group of $A_\delta$, $V=\sqrt{t/r}\,PU\Pi_\delta^A$, and $\psi_U^{A'^n}=\mathrm{Tr}_{A^n}[(V\otimes1)\phi^{\otimes n}(V\otimes1)^\dagger]$ the unnormalized code input. Then
--   $$\mathbb E_U\,\psi_U^{A'^n}=\Pi_\delta^{A'}(\phi^{A'})^{\otimes n}\Pi_\delta^{A'},\qquad\mathbb E_U\langle\psi_U|\psi_U\rangle=T:=\mathrm{Tr}\big(\Pi_\delta^{A'}(\phi^{A'})^{\otimes n}\big),$$
--   with every entry integrable. Hence, if $T>0$, the average of the normalized code inputs $\psi_U/\langle\psi_U|\psi_U\rangle$ under the measure reweighted by $\langle\psi_U|\psi_U\rangle/T$ is $\Pi_\delta^{A'}(\phi^{A'})^{\otimes n}\Pi_\delta^{A'}/T$.
--
--   **(ii)** For every $\delta>0$: $T_n=\mathrm{Tr}\big(\Pi_\delta^{A'}(\phi^{A'})^{\otimes n}\big)>0$ for all sufficiently large $n$, and
--   $$\Big\|\frac{\Pi_\delta^{A'}(\phi^{A'})^{\otimes n}\Pi_\delta^{A'}}{T_n}-(\phi^{A'})^{\otimes n}\Big\|_1\longrightarrow0\quad(n\to\infty).$$
--
--   Differences from the source:
--   - generalization: purification $|\phi\rangle^{AA'}$ with $A\simeq A'$ → any unit vector on $A\otimes A'$ with any finite $A$; the input is its marginal $\phi^{A'}$; reason: every density matrix has a purification with $A\simeq A'$, which is a special case
--   - generalization: $|R|=2^{nQ}$ → any rank $r\ge1$ with $R\subseteq A_\delta$; reason: the identity holds for every such $R$; the paper's codes are a special case
--   - reading: 'the resulting expected input state to the channel is the normalized version of $\Pi_\delta^{A'}(\phi^{A'})^{\otimes n}\Pi_\delta^{A'}$' after 'absorbing the normalizations of the code states into the induced measure' → $\mathbb E_U\psi_U=\Pi\phi^{\otimes n}\Pi$, $\mathbb E_U\langle\psi_U|\psi_U\rangle=T$, and the $\langle\psi_U|\psi_U\rangle/T$-reweighted average of $\psi_U/\langle\psi_U|\psi_U\rangle$ equals $\Pi\phi^{\otimes n}\Pi/T$ when $T>0$; reason: the sentence describes exactly these identities; the weight $\langle\psi_U|\psi_U\rangle$ is the norm of the unnormalized code state
--   - reading: 'close to $(\phi^{A'})^{\otimes n}$ by typicality' → for every fixed $\delta>0$: $T_n>0$ eventually and the trace distance tends to $0$ as $n\to\infty$; reason: trace distance is the paper's distance (pp. 3, 7); typicality is a large-$n$ statement for fixed $\delta$
--   - encoding: $\Pi_\delta$ defined from an eigenbasis of $\phi^{A'}$ with $H(\phi^{A'})$, for both $A^n$ and $A'^n$ → spectral projections of $(\phi^A)^{\otimes n}$ and $(\phi^{A'})^{\otimes n}$ onto eigenvalues $\lambda>0$ with $|-\frac1n\log_2\lambda-H|\le\delta$, $H$ the entropy of the respective marginal; reason: the condition depends only on the eigenvalue, so the basis and spectral definitions agree; zero eigenvalues have $-\log0=+\infty$; $H(\phi^A)=H(\phi^{A'})$ for a pure $\phi^{AA'}$
--   - encoding: Haar random unitary on $A_\delta$ → $JUJ^\dagger$ with $U$ Haar on $U(t)$ (`QAlgorithms.Schur.unitaryHaar t`) for an isometry $J$ onto $A_\delta$; reason: conjugation by $J$ is a group isomorphism $U(t)\cong U(A_\delta)$ carrying Haar measure to Haar measure
--   - encoding: $\langle\psi_U|\psi_U\rangle$ → $\mathrm{Re\,Tr}\,\psi_U^{A'^n}$; reason: the trace of a marginal of $|\psi\rangle\langle\psi|$ is $\langle\psi|\psi\rangle$
--   - encoding: expectations $\mathbb E_U$ → entrywise Bochner integrals with integrability asserted; reason: continuous integrands on a compact group; rules out Lean's junk value $0$
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Sec. 4, p. 9 (average input of the random codes; construction p. 7)

import Mathlib
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_b3.hex_17.Def_HHWYDecoupling_Typical

open Matrix MeasureTheory Filter Topology

namespace HHWYDecoupling

/-- **Average input of the random codes** (Sec. 4), arXiv:quant-ph/0702005v2, p. 9.
Let `|ϕ⟩^{AA′}` be a unit vector (a purification of the input `ϕ^{A′} = Tr_A ϕ^{AA′}`), `Π_δ^A`,
`Π_δ^{A′}` the `δ`-typical projections of `(ϕ^A)^{⊗n}`, `(ϕ^{A′})^{⊗n}`.

(i) For `δ > 0`, `n ≥ 1`, the typical subspace `A_δ ≠ 0` (given by an isometry `J : ℂ^t → A^n`,
`J J† = Π_δ^A`, `t ≥ 1`), a subspace `R ⊆ A_δ` with projection `P` of rank `r ≥ 1`, `U` Haar on the
unitary group of `A_δ`, and the unnormalized code input `ψ_U^{A′^n}`:
`E_U ψ_U^{A′^n} = Π_δ^{A′} (ϕ^{A′})^{⊗n} Π_δ^{A′}` and `E_U ⟨ψ_U|ψ_U⟩ = Tr(Π_δ^{A′} (ϕ^{A′})^{⊗n})`,
so, when that trace `T` is positive, the average of the normalized code inputs
`ψ_U / ⟨ψ_U|ψ_U⟩` under the measure reweighted by `⟨ψ_U|ψ_U⟩ / T` is the normalized
`Π_δ^{A′} (ϕ^{A′})^{⊗n} Π_δ^{A′} / T`.

(ii) For every `δ > 0`, `T_n = Tr(Π_δ^{A′} (ϕ^{A′})^{⊗n}) > 0` for all large `n`, and
`‖Π_δ^{A′} (ϕ^{A′})^{⊗n} Π_δ^{A′} / T_n − (ϕ^{A′})^{⊗n}‖₁ → 0`. -/
theorem average_input {α α' : Type} [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α']
    (ϕ : α × α' → ℂ) (hϕ : IsUnitVec ϕ) :
    let ρ : Matrix α' α' ℂ := WildeQIT.partialTraceLeft (ketbra ϕ)
    let ρA : Matrix α α ℂ := WildeQIT.partialTraceRight (ketbra ϕ)
    (∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 ≤ n → ∀ (t : ℕ) (J : Matrix (Fin n → α) (Fin t) ℂ),
      0 < t → IsIsometry J → J * Jᴴ = typicalProj ρA n δ →
      ∀ (P : Matrix (Fin n → α) (Fin n → α) ℂ) (r : ℕ),
        IsOrthProj P → P * typicalProj ρA n δ = P → P.rank = r → 0 < r →
        let μ := QAlgorithms.Schur.unitaryHaar t
        let ψ : Matrix.unitaryGroup (Fin t) ℂ → Matrix (Fin n → α') (Fin n → α') ℂ :=
          fun U => typicalCodeInput ϕ J P r (U : Matrix (Fin t) (Fin t) ℂ)
        let PiT := typicalProj ρ n δ
        let T : ℝ := (PiT * tensorPowMat n ρ).trace.re
        (∀ i j, Integrable (fun U => ψ U i j) μ ∧
          ∫ U, ψ U i j ∂μ = (PiT * tensorPowMat n ρ * PiT) i j) ∧
        (Integrable (fun U => (ψ U).trace.re) μ ∧
          ∫ U, (ψ U).trace.re ∂μ = T) ∧
        (0 < T → ∀ i j,
          Integrable (fun U => (((ψ U).trace.re / T : ℝ) : ℂ) * (((ψ U).trace.re)⁻¹ : ℂ) * ψ U i j) μ ∧
          ∫ U, (((ψ U).trace.re / T : ℝ) : ℂ) * (((ψ U).trace.re)⁻¹ : ℂ) * ψ U i j ∂μ =
            (PiT * tensorPowMat n ρ * PiT) i j / (T : ℂ))) ∧
    (∀ δ : ℝ, 0 < δ →
      (∀ᶠ n in atTop, 0 < (typicalProj ρ n δ * tensorPowMat n ρ).trace.re) ∧
      Tendsto (fun n : ℕ => WildeQIT.traceNorm
          ((((typicalProj ρ n δ * tensorPowMat n ρ).trace.re)⁻¹ : ℂ) •
              (typicalProj ρ n δ * tensorPowMat n ρ * typicalProj ρ n δ) - tensorPowMat n ρ))
        atTop (𝓝 0)) := by sorry

end HHWYDecoupling
