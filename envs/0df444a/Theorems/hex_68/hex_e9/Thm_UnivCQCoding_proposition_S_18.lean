-- Prove2me | Theorems.hex_68.hex_e9.Thm_UnivCQCoding_proposition_S_18
-- name    : UnivCQCoding.proposition_S_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:19.279261+00:00
-- url     : https://prove2.me/theorems/68e98816-a8a8-576d-887a-1f81d5efa959
-- title:
--   Proposition S.18 — regularized measured Augustin information equals the sandwiched one, $\alpha\in[1/2,1)$
-- statement:
--   **Proposition S.18** (Finite-block regularization, including $\alpha=1/2$). Let $W:\mathcal X\to\mathrm D(\mathbb C^d)$ be a classical-quantum channel and $P$ a probability distribution on $\mathcal X$. For every $\alpha\in[1/2,1)$,
--
--   $$\lim_{\ell\to\infty}\frac1\ell I^{{\rm Aug},\mathbb M}_\alpha(P^{\otimes\ell};W^{\otimes\ell})=\tilde I^{\rm Aug}_\alpha(P;W),$$
--
--   with $W^{\otimes\ell}(x^\ell)=\rho_{x_1}\otimes\cdots\otimes\rho_{x_\ell}$ and $P^{\otimes\ell}(x^\ell)=\prod_iP(x_i)$.
--
--   Differences from the source:
--   - encoding: real values → `EReal` values; reason: Lean convention; both sides are finite
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Proposition S.18, p. 27

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Proposition S.18** (Finite-block regularization, including `α = 1/2`; arXiv:2610.01941v1,
Proposition S.18, p. 27). Let `W : X → D(H)` be a classical-quantum channel and `P` a probability
distribution on `X`. Then
`lim_{ℓ→∞} (1/ℓ) I^{Aug,𝕄}_α(P^{⊗ℓ}; W^{⊗ℓ}) = Ĩ^Aug_α(P;W)` (C66) for every `α ∈ [1/2, 1)`.

`W^{⊗ℓ} : X^ℓ → D(H^{⊗ℓ})`, `xˡ ↦ ρ_{x₁} ⊗ ⋯ ⊗ ρ_{x_ℓ}`; `P^{⊗ℓ}(xˡ) = ∏ᵢ P(xᵢ)`.
`I^{Aug,𝕄}_α` is the measured and `Ĩ^Aug_α` the sandwiched Rényi Augustin information (A12);
values in `EReal`. -/
theorem proposition_S_18 {X : Type*} [Fintype X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (hP : IsProb P) (α : ℝ) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) :
    Filter.Tendsto
      (fun ℓ : ℕ => (((1 : ℝ) / ℓ : ℝ) : EReal) *
        augMeasured α (fun x : Fin ℓ → X => ∏ i, P (x i)) (fun x : Fin ℓ → X => chanOut W x))
      Filter.atTop (nhds (augSandwiched α P W)) := by sorry

end UnivCQCoding
