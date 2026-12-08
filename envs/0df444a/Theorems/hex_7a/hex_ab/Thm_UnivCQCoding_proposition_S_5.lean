-- Prove2me | Theorems.hex_7a.hex_ab.Thm_UnivCQCoding_proposition_S_5
-- name    : UnivCQCoding.proposition_S_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:02.598564+00:00
-- url     : https://prove2.me/theorems/7aabdb78-02df-59d6-a56f-9840d1bdf31a
-- title:
--   Proposition S.5 — Hoeffding exponent $H_\sigma(P,R)$ of the pinched pair (corrected: the threshold rate $R=\inf_{0<\alpha<1}J_\alpha(P,W|\sigma)$ is excluded)
-- statement:
--   **Proposition S.5** (Hoeffding exponent for the pinched states). Let $\sigma$ be a full-rank state on $\mathbb C^d$, $\{P_n\}$ a sequence of $n$-types converging to $P$, $x^n\in T^n_{P_n}$, $\rho_n=\mathcal P_{\sigma^{\otimes n}}(\rho_{x^n})$, $\sigma_n=\sigma^{\otimes n}$, and $R>0$ with $R\neq J_0:=\inf_{0<\alpha<1}J_\alpha(P,W|\sigma)$. For type-II levels $\mu_n>0$ with $-\frac1n\log\mu_n\to R$,
--
--   $$\lim_{n\to\infty}-\frac1n\log\alpha_{\mu_n}(\rho_n\|\sigma_n)=H_\sigma(P,R)=\sup_{0<\alpha<1}\frac{1-\alpha}\alpha\big[J_\alpha(P,W|\sigma)-R\big].$$
--
--   Differences from the source:
--   - correction: every $R>0$ → every $R>0$ except $R=J_0:=\inf_{0<\alpha<1}J_\alpha(P,W|\sigma)$; reason: (B23) is false at that rate: one letter, $\rho=|0\rangle\langle0|$, $\sigma=I/2$, $R=\log2$ gives $J_\alpha\equiv\log2$ and $H_\sigma(P,\log2)=0$, while the test $|0^n\rangle\langle0^n|$ has type-II error $2^{-n}=e^{-nR}$ and type-I error $0$, so the left side is $+\infty$ (DISPROOF.md); every other rate is kept
--   - generalization: $\mu_n$ (not defined in the statement; the Hoeffding setting of §B.2 has level $e^{-nR}$) → every sequence $\mu_n>0$ with $-\frac1n\log\mu_n\to R$; reason: contains $\mu_n=e^{-nR}$; Proposition S.6 applies it with $\mu_n=2/M_n$
--   - encoding: (B25) writes $r$ → $R$; reason: notation slip
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Proposition S.5, p. 14

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences
import Definitions.hex_ee.hex_cc.Def_UnivCQCoding_HypothesisTesting

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Proposition S.5** (Hoeffding exponent for the pinched states; arXiv:2610.01941v1,
Proposition S.5, p. 14). Let `σ` be a full-rank state, `{Pₙ}` a sequence of `n`-types converging
to a probability distribution `P`, and `R > 0`. With `ρₙ = 𝒫_{σ^{⊗n}}(ρ_{xⁿ})`, `xⁿ ∈ T^n_{Pₙ}`,
and `σₙ = σ^{⊗n}`,
`lim_{n→∞} −(1/n) log α_{μₙ}(ρₙ‖σₙ) = H_σ(P,R)` (B23),
`H_σ(P,R) = sup_{0<α<1} ((1−α)/α)[J_α(P,W|σ) − R]` (B22).

The type-II levels `μₙ > 0` are any sequence with `−(1/n) log μₙ → R` (e.g. `μₙ = e^{−nR}`).
Exponents in `EReal` (`−log 0 = +∞`; `H_σ` may be `+∞`).
Corrected: the rate `R = J₀ := inf_{0<α<1} J_α(P,W|σ)` (the threshold below which `H_σ(P,R) = +∞`)
is excluded. As printed the proposition fails there: for one letter with `ρ = |0⟩⟨0|`,
`σ = I/2` and `R = log 2`, `J_α ≡ log 2`, so `H_σ(P, log 2) = 0`, while the test `|0ⁿ⟩⟨0ⁿ|` has
type-II error `2^{−n} = e^{−nR}` and type-I error `0`, so the left side is `+∞`. -/
theorem proposition_S_5 {X : Type*} [Fintype X] [DecidableEq X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (Pn : ℕ → X → ℝ) (hPn : Filter.Tendsto Pn Filter.atTop (nhds P))
    (x : (n : ℕ) → Fin n → X) (hx : ∀ n, HasType (x n) (Pn n))
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosDef) (hσtr : σ.trace = 1)
    (R : ℝ) (hR : 0 < R) (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n)
    (hμR : Filter.Tendsto (fun n : ℕ => -Real.log (μ n) / n) Filter.atTop (nhds R))
    (hRJ0 : (R : EReal) ≠ ⨅ α : Set.Ioo (0 : ℝ) 1, Jfun α P W σ) :
    Filter.Tendsto
      (fun n : ℕ => errExp n
        (alphaMu (μ n) (pinch (tensorPow σ n) (chanOut W (x n))) (tensorPow σ n)))
      Filter.atTop (nhds (hoeffdingH P W σ R)) := by sorry

end UnivCQCoding
