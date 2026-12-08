-- Prove2me | Theorems.hex_b8.hex_41.Thm_CityGSW_mul_noise
-- name    : CityGSW.mul_noise
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:06.714011+00:00
-- url     : https://prove2.me/theorems/b84180dc-2ee9-5601-8bfd-cb7359b5925e
-- title:
--   Asymmetric noise growth of homomorphic multiplication
-- statement:
--   Throughout, $q=2^k$, $|v|$ is the absolute value of the representative of $v\in\mathbb{Z}_q$ in $(-q/2,q/2]$, rows are indexed by a finite set $\iota$, $N=|\iota|\,k$, $G$ is the gadget matrix, $G^{-1}$ is bit decomposition, $\mathrm{err}_t(C,\mu)=t^{\mathsf T}C-\mu\,t^{\mathsf T}G$, and $C$ is a $B$-noisy encryption of $\mu$ under $t$ if every coordinate of $\mathrm{err}_t(C,\mu)$ has absolute value at most $B$. If $C_1$ is a $B_1$-noisy encryption of $\mu_1$ and $C_2$ is a $B_2$-noisy encryption of $\mu_2$ under $t$ (with $\mu_1,\mu_2\in\mathbb{Z}_q$ arbitrary), then $C_1G^{-1}(C_2)$ is an $(N B_1+|\mu_1|B_2)$-noisy encryption of $\mu_1\mu_2$ under $t$.
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (noise of homomorphic multiplication); J. Alperin-Sheriff, C. Peikert, Faster Bootstrapping with Polynomial Error, CRYPTO 2014, https://eprint.iacr.org/2014/094 (asymmetry in the two arguments) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Asymmetric noise growth of multiplication** (cf. Gentry–Sahai–Waters 2013): if `C₁`
encrypts `μ₁` with error at most `B₁` and `C₂` encrypts `μ₂` with error at most `B₂`, then
`C₁ ⊡ C₂` encrypts `μ₁ μ₂` with error at most `N · B₁ + |μ₁| · B₂`, `N = |ι| · k`. -/
theorem mul_noise {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k)
    (C₁ C₂ : CT ι k) (μ₁ μ₂ : Zq k) (B₁ B₂ : ℕ)
    (h₁ : Noisy t C₁ μ₁ B₁) (h₂ : Noisy t C₂ μ₂ B₂) :
    Noisy t (mul C₁ C₂) (μ₁ * μ₂) (Fintype.card ι * k * B₁ + absZ μ₁ * B₂) := by sorry

end CityGSW
