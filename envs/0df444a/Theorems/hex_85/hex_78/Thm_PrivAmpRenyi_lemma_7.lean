-- Prove2me | Theorems.hex_85.hex_78.Thm_PrivAmpRenyi_lemma_7
-- name    : PrivAmpRenyi.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:11.971674+00:00
-- url     : https://prove2.me/theorems/85781297-33f6-562c-b555-7ae2888276c0
-- title:
--   Lemma 7 — interpolation of expected $\alpha$-norms between the 1-norm and the 2-norm, with a CQ clause
-- statement:
--   **Lemma 7.** Let $h$ be a random variable taking values in a set $\mathcal H$ (distribution $p$), for each $h\in\mathcal H$ let $\mathcal N^h:\mathrm L(A)\to\mathrm L(B)$ be any superoperator (any linear map), and let $\alpha\in(1,2]$. Then, for any positive semidefinite $\rho_{AE}$ and any $\sigma_E\in\mathrm D(E)$ such that $\big\|\sigma_E^{\frac{1-\alpha}{2\alpha}}\rho_{AE}\sigma_E^{\frac{1-\alpha}{2\alpha}}\big\|_\alpha=1$:
--
--   1. $$\mathbb E_h\Big\|\mathcal N^h\big(\sigma_E^{\frac{1-\alpha}{2\alpha}}\rho_{AE}\sigma_E^{\frac{1-\alpha}{2\alpha}}\big)\Big\|_\alpha\le\Big(\sup_{\eta\in\mathrm N(A\otimes E):\|\eta\|_1=1}\mathbb E_h\|\mathcal N^h(\eta)\|_1\Big)^{\frac2\alpha-1}\Big(\sup_{\eta\in\mathrm N(A\otimes E):\|\eta\|_2=1}\mathbb E_h\|\mathcal N^h(\eta)\|_2\Big)^{2\frac{\alpha-1}{\alpha}};$$
--   2. if moreover $\rho_{AE}$ is CQ, the same bound holds with both suprema restricted to normal CQ operators $\eta$.
--
--   $\mathcal N^h$ acts as $\mathcal N^h\otimes\mathrm{id}_E$, $\sigma_E^{\frac{1-\alpha}{2\alpha}}$ as $\mathbb 1_A\otimes\sigma_E^{\frac{1-\alpha}{2\alpha}}$ with the power taken on the support of $\sigma_E$, and $\|\cdot\|_p$ are Schatten norms.
--
--   **Formalization Note** Expectations are $\sum_h p(h)\|\cdot\|$ in $[0,\infty]$, and the two powers are taken in $[0,\infty]$, where $x^0=1$ (at $\alpha=2$ the first factor is $1$, as in the paper) and $0\cdot\infty=0$.
--
--   Differences from the source:
--   - generalization: $\rho_{AE}\in\mathrm D(A\otimes E)$ → $\rho_{AE}$ any positive semidefinite operator; reason: the statement and its proof use only the normalization $\|\sigma^{\frac{1-\alpha}{2\alpha}}\rho\sigma^{\frac{1-\alpha}{2\alpha}}\|_\alpha=1$, never $\operatorname{Tr}\rho=1$, and the proof of Theorem 8 applies the lemma to a rescaled $\omega_{AE}$; density operators are the special case
--   - reading: $\max_\eta$ → $\sup_\eta$ over the same sets; reason: the supremum equals the maximum whenever the maximum is attained, and is well defined when $\mathcal H$ is infinite and attainment is not clear
--   - encoding: $\mathbb E_h\|\cdot\|$ and the real powers → $\sum_h p(h)\|\cdot\|$ and powers in $[0,\infty]$; reason: expectations of nonnegative quantities without summability side conditions; equal values whenever the expectations are finite
--   - encoding: $\sigma_E^{\frac{1-\alpha}{2\alpha}}$ → $\mathbb 1_A\otimes\sigma_E^{\frac{1-\alpha}{2\alpha}}$ with the power on the support of $\sigma_E$; reason: the paper's convention for negative powers of a possibly singular $\sigma$ (Definition 1)
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Lemma 7, p. 8

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_a8.hex_55.Def_PrivAmpRenyi_SandwichedRenyi
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels

open Matrix
open scoped ComplexOrder ENNReal

namespace PrivAmpRenyi

/-- **Lemma 7** (Dupuis, arXiv:2105.05342v2, Lemma 7, p. 8). Let `h` be a random variable taking
values in a set `𝓗` (distribution `p`), for each `h` let `N^h : L(A) → L(B)` be any superoperator,
and let `α ∈ (1, 2]`. For any `ρ_AE` and `σ_E ∈ D(E)` with
`‖σ_E^{(1-α)/(2α)} ρ_AE σ_E^{(1-α)/(2α)}‖_α = 1`:

(i) `𝔼_h ‖N^h(σ^{(1-α)/(2α)} ρ σ^{(1-α)/(2α)})‖_α ≤
     (max_{η ∈ N(A⊗E), ‖η‖₁ = 1} 𝔼_h ‖N^h(η)‖₁)^{2/α − 1} ·
     (max_{η ∈ N(A⊗E), ‖η‖₂ = 1} 𝔼_h ‖N^h(η)‖₂)^{2(α−1)/α}`;

(ii) if `ρ_AE` is CQ, the same bound holds with both maximizations restricted to CQ operators.

`N^h` acts as `N^h ⊗ id_E`. Expectations are `∑' h, p h * ‖·‖` in `ℝ≥0∞`; `max` is read as the
supremum `⨆` over the stated sets (normal `η`, resp. normal CQ `η`, with `‖η‖₁ = 1`, resp.
`‖η‖₂ = 1`); powers are `ℝ≥0∞` powers. `ρ_AE` is any positive semidefinite operator (the paper
states `ρ_AE ∈ D(A ⊗ E)`; its trace is never used, only the normalization). -/
theorem lemma_7 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H)
    (N : H → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ) (hρ : ρ.PosSemidef) (hσ : IsDensity σ)
    (hnorm : WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (sandwichedOp α σ ρ) = 1) :
    (∑' h, p h * ENNReal.ofReal
        (WHMultiplicativity.schattenNorm (ENNReal.ofReal α) (tensorId (N h) (sandwichedOp α σ ρ))) ≤
      (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            IsNormal η ∧ WHMultiplicativity.schattenNorm 1 η = 1},
          ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 1 (tensorId (N h) η.1)))
          ^ (2 / α - 1) *
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
            IsNormal η ∧ WHMultiplicativity.schattenNorm 2 η = 1},
          ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 2 (tensorId (N h) η.1)))
          ^ (2 * ((α - 1) / α))) ∧
    (IsCQ ρ →
      ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm (ENNReal.ofReal α)
            (tensorId (N h) (sandwichedOp α σ ρ))) ≤
        (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
              IsNormal η ∧ IsCQ η ∧ WHMultiplicativity.schattenNorm 1 η = 1},
            ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 1 (tensorId (N h) η.1)))
            ^ (2 / α - 1) *
          (⨆ η : {η : Matrix (A × E) (A × E) ℂ //
              IsNormal η ∧ IsCQ η ∧ WHMultiplicativity.schattenNorm 2 η = 1},
            ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 2 (tensorId (N h) η.1)))
            ^ (2 * ((α - 1) / α))) := by sorry

end PrivAmpRenyi
