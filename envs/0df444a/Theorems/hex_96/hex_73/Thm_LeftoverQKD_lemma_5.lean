-- Prove2me | Theorems.hex_96.hex_73.Thm_LeftoverQKD_lemma_5
-- name    : LeftoverQKD.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:48.305706+00:00
-- url     : https://prove2.me/theorems/967387ad-409a-5d88-9c45-bdb78d311e3d
-- title:
--   Lemma 5 — Hermitian approximation of purified distance: $R\le\rho$, $\mathrm{Tr}(\rho-R)\le1-g^2$, $\|R\|_\sigma^2\le\lambda g^2(4-3g^2)$ (corrected: CQ clause assumes $\rho'$ or $\sigma$ CQ)
-- statement:
--   Let $\rho,\rho'$ be subnormalised operators on a finite-dimensional space with generalised root fidelity $g=F(\rho,\rho')$ (so $P(\rho,\rho')=\sqrt{1-g^2}$), and let $\sigma\ge0$ and $\lambda\in\mathbb R$ satisfy $\rho'\le\lambda\sigma$.
--
--   1. There is a Hermitian $R\le\rho$ with (A15)
--   $$\|\rho-R\|_1=\operatorname{Tr}(\rho-R)\le1-g^2,\qquad \|R\|^2_\sigma\le\lambda g^2(4-3g^2).$$
--   2. If $\rho$ is classical–quantum on $XE$ and $\rho'$ or $\sigma$ is classical–quantum (block diagonal in $X$), then $R$ can be taken classical–quantum too, with the same bounds.
--
--   Differences from the source:
--   - generalization: $\sigma$ a state → any positive semidefinite $\sigma$ (and any real $\lambda$); reason: for $\sigma\ne0$ put $\sigma_1=\sigma/\operatorname{Tr}\sigma$, $\lambda_1=\lambda\operatorname{Tr}\sigma$; then $\rho'\le\lambda_1\sigma_1$ and $\|R\|^2_{\sigma_1}=\operatorname{Tr}\sigma\,\|R\|^2_\sigma$, so the Lean statement specializes to the source and is used with $\sigma=I_X\otimes\sigma_E$ (trace $|X|$) in Proposition 3 and Theorem 1
--   - correction: "If $\rho$ is classical–quantum, $R$ can be taken to be classical–quantum too" (for arbitrary $\rho'$ and $\sigma$) → the CQ clause assumes $\rho$ classical–quantum and $\rho'$ or $\sigma$ classical–quantum; reason: the printed clause is false: $\rho=|0\rangle\langle0|$, $\rho'=\sigma=|+\rangle\langle+|$, $\lambda=1$ (E trivial) give $g^2=1/2$, and a diagonal $R=\mathrm{diag}(a,b)$ has $\|R\|^2_\sigma<\infty$ only if $a+b=0$, whence $\operatorname{Tr}(\rho-R)=1>1-g^2$; with $\rho'$ CQ the proof's blockwise polar unitaries (p. 18) give a CQ $R$, and with $\sigma$ CQ the pinching of the general $R$ onto the blocks of $X$ keeps $R\le\rho$ and $\operatorname{Tr}(\rho-R)$ and does not increase $\|R\|_\sigma$; every use in the paper (Proposition 3, Theorem 1) has $\rho'$ CQ and $\sigma=I_X\otimes\sigma_E$ CQ; excluded case: CQ $\rho$ with neither $\rho'$ nor $\sigma$ block diagonal, which contains the counterexample (see DISPROOF.md)
--   - encoding: the hypothesis $P(\rho,\rho')=\sqrt{1-g^2}$ with $g=F(\rho,\rho')$ → no separate hypothesis, $g$ written as `genFidelity ρ ρ'`; reason: the hypothesis is the definition (A3) of $P$
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Lemma 5, p. 17

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Lemma 5** (Hermitian approximation of purified distance; arXiv:2609.38306v1, p. 17;
corrected CQ clause). Let `ρ, ρ'` be subnormalised with generalised root fidelity
`g = F(ρ, ρ')` (so `P(ρ, ρ') = √(1 − g²)`), and let `σ ≥ 0` and `λ` satisfy `ρ' ≤ λσ`.

(i) There is a Hermitian `R ≤ ρ` with `‖ρ − R‖₁ = Tr(ρ − R) ≤ 1 − g²` and
`‖R‖²_σ ≤ λ g² (4 − 3g²)` (A15).

(ii) (CQ clause, corrected) If `ρ` is classical–quantum on `X × E` **and `ρ'` or `σ` is
classical–quantum (block diagonal in `X`)**, `R` can be taken classical–quantum too. -/
theorem lemma_5 :
    (∀ {d : Type} [Fintype d] [DecidableEq d] (ρ ρ' σ : Matrix d d ℂ) (lam : ℝ),
      IsSubnorm ρ → IsSubnorm ρ' → σ.PosSemidef → ρ' ≤ (lam : ℂ) • σ →
      ∃ R : Matrix d d ℂ, R.IsHermitian ∧ R ≤ ρ ∧
        WildeQIT.traceNorm (ρ - R) = (ρ - R).trace.re ∧
        (ρ - R).trace.re ≤ 1 - genFidelity ρ ρ' ^ 2 ∧
        buresSq σ R ≤
          ENNReal.ofReal (lam * genFidelity ρ ρ' ^ 2 * (4 - 3 * genFidelity ρ ρ' ^ 2))) ∧
    (∀ {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
      (ρ : X → Matrix E E ℂ) (ρ' σ : Matrix (X × E) (X × E) ℂ) (lam : ℝ),
      IsSubnormCQ ρ → IsSubnorm ρ' → σ.PosSemidef → ρ' ≤ (lam : ℂ) • σ →
      ((∃ ρ'b : X → Matrix E E ℂ, ρ' = cqOp ρ'b) ∨ (∃ σb : X → Matrix E E ℂ, σ = cqOp σb)) →
      ∃ R : X → Matrix E E ℂ, (cqOp R).IsHermitian ∧ cqOp R ≤ cqOp ρ ∧
        WildeQIT.traceNorm (cqOp ρ - cqOp R) = (cqOp ρ - cqOp R).trace.re ∧
        (cqOp ρ - cqOp R).trace.re ≤ 1 - genFidelity (cqOp ρ) ρ' ^ 2 ∧
        buresSq σ (cqOp R) ≤
          ENNReal.ofReal (lam * genFidelity (cqOp ρ) ρ' ^ 2 *
            (4 - 3 * genFidelity (cqOp ρ) ρ' ^ 2))) := by sorry

end LeftoverQKD
