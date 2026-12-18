-- Prove2me | Theorems.hex_4d.hex_ce.Thm_PlanckThermal_eq_C15
-- name    : PlanckThermal.eq_C15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:02.765378+00:00
-- url     : https://prove2.me/theorems/4dce1e63-d779-58e5-9760-3e1db0b4a83c
-- title:
--   Eq. (C.15) — $\varepsilon_{\max}=\pi/4$: the bound is trivial for $\varepsilon\ge\pi/4$
-- statement:
--   With the Bures-angle normalization ($0\le D\le\pi/2$) the tolerated error has to be below $\varepsilon_{\max}=\pi/4$:
--
--   1. for $\beta>0$, every set $\mathcal H$ of Hermitian operators and every $\varepsilon\ge\pi/4$, $\chi(\mathcal H,\varepsilon)\le0$, so the bound (C.13) is trivial;
--   2. for any two density matrices $\omega_1,\omega_2$ there is a density matrix $\bar\omega$ with $D(\omega_1,\bar\omega)\le\pi/4$ and $D(\omega_2,\bar\omega)\le\pi/4$, so preparing $\bar\omega$ instantly is a $\pi/4$-thermalization machine for $\{H^{(1)},H^{(2)}\}$;
--   3. for a qubit, $D(I/2,\rho)\le\pi/4$ for every density matrix $\rho$.
--
--   Differences from the source:
--   - reading: "$\varepsilon$ should be between $0$ and $\varepsilon_{\max}=\pi/4$ in order to yield a nontrivial bound" → clause 1: $\varepsilon\ge\pi/4\Rightarrow\chi(\mathcal H,\varepsilon)\le0$; reason: this is the precise content of "nontrivial"
--   - generalization: "any two given (thermal) states $\omega(\beta,H^{(1)})$, $\omega(\beta,H^{(2)})$" → any two density matrices; reason: the parenthetical "(thermal)" marks the application; Gibbs states are density matrices
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (C.15) and remarks, p. SM 7 (PDF p. 14)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (C.15) and remarks** (p. SM 7). With the Bures-angle normalization the tolerated error
must lie below `ε_max = π/4` for a nontrivial bound:
(a) for `β > 0`, every set `ℋ` of Hermitian operators and every `ε ≥ π/4`, `χ(ℋ, ε) ≤ 0`;
(b) for any two density matrices `ω₁, ω₂` there is a density matrix `ω̄` with
`D(ω₁, ω̄) ≤ π/4` and `D(ω₂, ω̄) ≤ π/4`;
(c) for a qubit, `D(I/2, ρ) ≤ π/4` for every density matrix `ρ`. -/
theorem eq_C15 :
    (∀ (d : Type) [Fintype d] [DecidableEq d] (β : ℝ), 0 < β → ∀ (ℋ : Set (Matrix d d ℂ)),
        (∀ H ∈ ℋ, H.IsHermitian) → ∀ ε : ℝ, Real.pi / 4 ≤ ε → chi β ℋ ε ≤ 0) ∧
    (∀ (d : Type) [Fintype d] [DecidableEq d] (ω₁ ω₂ : Matrix d d ℂ), IsDensity ω₁ →
        IsDensity ω₂ → ∃ ωbar : Matrix d d ℂ, IsDensity ωbar ∧
          buresAngle ω₁ ωbar ≤ Real.pi / 4 ∧ buresAngle ω₂ ωbar ≤ Real.pi / 4) ∧
    (∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsDensity ρ →
        buresAngle ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ρ ≤ Real.pi / 4) := by sorry

end PlanckThermal
