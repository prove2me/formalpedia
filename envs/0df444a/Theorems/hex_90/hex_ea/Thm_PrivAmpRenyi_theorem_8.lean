-- Prove2me | Theorems.hex_90.hex_ea.Thm_PrivAmpRenyi_theorem_8
-- name    : PrivAmpRenyi.theorem_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:42.698479+00:00
-- url     : https://prove2.me/theorems/90ea4c08-6159-5b05-8357-f2841f7dff89
-- title:
--   Theorem 8 (main theorem) — Rényi-$\alpha$ bound for privacy amplification and decoupling without smoothing, quantum and CQ clauses
-- statement:
--   **Theorem 8 (Main theorem).** Let $\alpha\in(1,2]$ and $\lambda\ge0$. Let $\rho_{AE}\in\mathrm D(A\otimes E)$ and $\sigma_E\in\mathrm D(E)$ be such that $\rho_{AE}$ is supported on $A\otimes\operatorname{supp}(\sigma_E)$.
--
--   1. If $\{\mathcal R^h_{A\to C}:h\in\mathcal H\}$ is a $\lambda$-randomizing family of channels with distribution $p$, then
--   $$\mathbb E_h\big\|(\mathcal R^h-\mathcal U)(\rho_{AE})\big\|_1\le2^{\frac2\alpha-1}\cdot2^{\frac{\alpha-1}{\alpha}\left(\log|C|-H_\alpha(A|E)_{\rho|\sigma}+2\log\lambda\right)} .$$
--   2. Furthermore, if $\rho_{AE}$ is CQ and $\{\mathcal R^h:h\in\mathcal H\}$ is a $\lambda$-randomizing family of hash functions (Definition 4, CQ case), the same bound holds.
--
--   Logarithms are base 2, $\mathcal U$ is the perfectly randomizing channel, $(\mathcal R^h-\mathcal U)(\rho_{AE})$ means $((\mathcal R^h-\mathcal U)\otimes\mathrm{id}_E)(\rho_{AE})$, $\mathcal H$ is an arbitrary set with a probability distribution $p$, and $H_\alpha(A|E)_{\rho|\sigma}$ is the sandwiched Rényi entropy of Definition 1, which is finite under the support hypothesis.
--
--   **Formalization Note** The expectation is $\sum_h p(h)\|\cdot\|_1$ in $[0,\infty]$, compared with the (real, nonnegative) right-hand side. The factor $2^{\frac{\alpha-1}{\alpha}\cdot2\log\lambda}$ is written $\lambda^{2(\alpha-1)/\alpha}$.
--
--   Differences from the source:
--   - reading: $\alpha$ not quantified in the statement → $1<\alpha\le2$; reason: the abstract (p. 1), eq. (3) (p. 2) and Lemma 7 (p. 8), on which the proof rests, all fix $\alpha\in(1,2]$
--   - encoding: $2^{\frac{\alpha-1}{\alpha}\cdot2\log\lambda}$ → $\lambda^{2(\alpha-1)/\alpha}$ with $\lambda\ge0$; reason: equal for $\lambda>0$; at $\lambda=0$ the printed factor is $2^{-\infty}=0$, the same value, and avoids $\log 0$
--   - generalization: a $\lambda$-randomizing family (side system implicit) → a family that is $\lambda$-randomizing for the side system $E$ of $\rho_{AE}$; reason: a weaker hypothesis — a family randomizing for every side system is in particular randomizing for $E$, so the source statement is a special case
--   - encoding: $H_\alpha(A|E)_{\rho|\sigma}$ → the finite branch $\frac1{1-\alpha}\log_2\operatorname{Tr}[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha]$ of Definition 1; reason: under the support hypothesis Definition 1 takes exactly this real value
--   - encoding: $\mathbb E_h\|\cdot\|_1$ → $\sum_h p(h)\|\cdot\|_1$ in $[0,\infty]$; reason: expectation of a nonnegative quantity without summability side conditions
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Theorem 8, p. 10

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_a8.hex_55.Def_PrivAmpRenyi_SandwichedRenyi
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels
import Definitions.hex_15.hex_9e.Def_PrivAmpRenyi_Randomizing

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace PrivAmpRenyi

/-- **Theorem 8** (Main theorem; Dupuis, arXiv:2105.05342v2, Theorem 8, p. 10). Let `α ∈ (1, 2]`,
`ρ_AE ∈ D(A ⊗ E)` and `σ_E ∈ D(E)` with `ρ_AE` supported on `A ⊗ supp(σ_E)`, and `λ ≥ 0`.

(i) For every `λ`-randomizing family of channels `{R^h_{A→C} : h ∈ 𝓗}` with distribution `p`,
`𝔼_h ‖(R^h − U)(ρ_AE)‖₁ ≤ 2^{2/α − 1} · 2^{((α−1)/α)(log |C| − H_α(A|E)_{ρ|σ} + 2 log λ)}`.

(ii) If `ρ_AE` is CQ and `{R^h}` is a `λ`-randomizing family of hash functions, the same bound
holds.

Logarithms are base 2; `H_α(A|E)_{ρ|σ}` is the finite branch of Definition 1 (which applies by the
support hypothesis); the factor `2^{((α−1)/α) · 2 log λ}` is written `λ^{2(α−1)/α}` (equal for
`λ > 0`, and both are `0` at `λ = 0`). `(R^h − U)(ρ_AE)` is `((R^h − U) ⊗ id_E)(ρ_AE)`; the
expectation is `∑' h, p h * ‖·‖₁` in `ℝ≥0∞`; the randomizing property is required for the side
system `E` of `ρ_AE`. -/
theorem theorem_8 {A C E : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {H : Type*} (p : PMF H) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (lam : ℝ) (hlam : 0 ≤ lam) (ρ : Matrix (A × E) (A × E) ℂ) (σ : Matrix E E ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hsupp : SupportedOn ρ ((1 : Matrix A A ℂ) ⊗ₖ σ)) :
    (∀ R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ), (∀ h, IsChannel (R h)) →
      IsRandomizing E p R lam →
      ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1 (tensorId (R h - unifChannel A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - sandwichedEntropy α ρ σ)) *
          lam ^ (2 * ((α - 1) / α)))) ∧
    (∀ hash : H → A → C, IsRandomizingCQ E p hash lam → IsCQ ρ →
      ∑' h, p h * ENNReal.ofReal
          (WHMultiplicativity.schattenNorm 1
            (tensorId (hashChannel (hash h) - unifChannel A C) ρ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
          (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - sandwichedEntropy α ρ σ)) *
          lam ^ (2 * ((α - 1) / α)))) := by sorry

end PrivAmpRenyi
