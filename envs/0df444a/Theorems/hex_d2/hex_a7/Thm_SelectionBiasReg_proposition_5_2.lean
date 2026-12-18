-- Prove2me | Theorems.hex_d2.hex_a7.Thm_SelectionBiasReg_proposition_5_2
-- name    : SelectionBiasReg.proposition_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:34.84025+00:00
-- url     : https://prove2.me/theorems/d2a7534a-7567-526f-8f7e-074a3403b733
-- title:
--   Proposition 5.2 — Heckman's selection probability is the displayed probit
-- statement:
--   Under Heckman's model ($y=w^\top x+\xi$, $d=1\{v^\top x+\xi'>0\}$, $(\xi,\xi')$ jointly normal with variances $\sigma^2,\sigma'^2$, correlation $\rho\in(-1,1)$, independent of $x$), the selection probability $s^\star(x,y)=\Pr(d=1\mid X=x,Y=y)$ is $\Phi\big((x^\top v/\sigma'+\rho(y-x^\top w)/\sigma)/\sqrt{1-\rho^2}\big)$.
--
--   Differences from the source:
--   - encoding: $s^\star(x,y)=\Pr(d=1\mid X=x,Y=y)$ equals the probit → the probit is a version: $\Pr(d=1,(X,Y)\in A)=E[\Phi(\dots)1_A(X,Y)]$ for all measurable $A$; reason: conditional probabilities are defined up to a.e. equality
--   - encoding: $(\xi,\xi')$ jointly normal with the given moments → $\xi=\sigma Z_1$, $\xi'=\sigma'(\rho Z_1+\sqrt{1-\rho^2}Z_2)$, $Z_1,Z_2$ independent standard normals independent of $X$; reason: every such pair has this joint law with $X$; the claim depends only on that law
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Proposition 5.2, p. 26

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Proposition 5.2** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Proposition 5.2,
p. 26). Let `s⋆(x, y) = Pr(d = 1 | X = x, Y = y)` be the probability that `(x, y)` is observed. Under
Heckman's model (Definition 1: `y = w⊤x + ξ`, `d⋆ = v⊤x + ξ′`, `d = 1{d⋆ > 0}`, `(ξ, ξ′)` jointly
normal with `ξ ∼ N(0, σ²)`, `ξ′ ∼ N(0, σ′²)`, `Corr(ξ, ξ′) = ρ ∈ (−1, 1)`, `(ξ, ξ′) ⊥ x`),
`s⋆(x, y) = Φ((x⊤v/σ′ + ρ(y − x⊤w)/σ) / √(1 − ρ²))`.

**Formalization Note.** A conditional probability is defined up to a.e. equality; the statement
is that the displayed probit function is a version of `Pr(d = 1 | X, Y)`: for every measurable
`A ⊆ ℝ^d × ℝ`, `Pr(d = 1, (X, Y) ∈ A) = E[Φ(…)(X, Y) · 1_A(X, Y)]`. The covariate law is arbitrary.
The jointly normal pair is written `ξ = σ Z₁`, `ξ′ = σ′(ρ Z₁ + √(1 − ρ²) Z₂)` with `Z₁, Z₂`
independent standard normals independent of `X` (`HeckmanNoise`), which is the general such pair
in law. -/
theorem proposition_5_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → Rd d) (Z₁ Z₂ : Ω → ℝ) (hM : HeckmanNoise P X Z₁ Z₂) (v w : Rd d)
    (ρ σ σ' : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hσ : 0 < σ) (hσ' : 0 < σ') :
    IsCondProbVersion P
      {ω | 0 < inner ℝ v (X ω) + σ' * (ρ * Z₁ ω + Real.sqrt (1 - ρ ^ 2) * Z₂ ω)}
      (fun ω => (X ω, inner ℝ w (X ω) + σ * Z₁ ω))
      (fun p => heckmanSelector v w ρ σ σ' p.1 p.2) := by sorry

end SelectionBiasReg
