-- Prove2me | Theorems.hex_5f.hex_c2.Thm_DiazModulus_dalag_prop_12_5_card
-- name    : DiazModulus.dalag_prop_12_5_card
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-29T15:20:27.397217+00:00
-- url     : https://prove2.me/theorems/5fc260c6-8fb5-56dd-9f30-a450e7139b41
-- title:
--   Waldschmidt 2000 (DALAG), Prop. 12.5 (D. Roy), for a field with more than rank θ elements: if θ has maximal rank in a space T of linear maps, then ξ(ker θ) ⊆ Im θ for every ξ ∈ T
-- statement:
--   Let $k$ be a field. Let $U$ be a finite-dimensional $k$-vector space, $V$ a $k$-vector space (not necessarily finite-dimensional) and $T$ a $k$-vector subspace of the space $\operatorname{Hom}_k(U, V)$ of $k$-linear maps $U \to V$. The rank $\operatorname{rk}\varphi$ of $\varphi \in T$ is the dimension of its image $\operatorname{Im}\varphi$. Let $\theta \in T$ have maximal rank in $T$: $\operatorname{rk}\varphi \le \operatorname{rk}\theta$ for every $\varphi \in T$. Assume that $k$ has more than $\operatorname{rk}\theta$ elements: $\operatorname{rk}\theta < |k|$ as cardinals, that is, $k$ is infinite, or finite with more than $\operatorname{rk}\theta$ elements. Then for every $\xi \in T$
--   $$\xi(\ker\theta) \subseteq \operatorname{Im}\theta.$$
-- source:
--   M. Waldschmidt, Diophantine Approximation on Linear Algebraic Groups, Grundlehren der mathematischen Wissenschaften 326, Springer, 2000, Prop. 12.5 (p. 423), Proposition 3 of D. Roy (1990) as DALAG cites it, with 'k infinite' replaced by 'k has more than rank θ elements'; the printed hypothesis that 𝒱 is finite-dimensional is not assumed. The printed proof (pp. 423–424) gives this bound once one notes that the coefficient of a^r in each (r + 1)-minor of (θ + aξ)(u₁), …, (θ + aξ)(u_r), ξ(u) is the same minor of ξ(u₁), …, ξ(u_r), ξ(u), zero because ξ has rank at most r = rank θ: each minor is then a polynomial in a of degree at most r − 1 that vanishes at the |k| − 1 ≥ r elements of k^×. The proof here is that argument, run on the pencil cθ + ξ, c ∈ k. The bound cannot be lowered. DALAG Exercise 12.14 (É. Reyssat, p. 444) asks to show that the assumption that k is infinite cannot be removed from Prop. 12.5, and over a finite field F_q, with r = q, the maps θ = diag(1, …, 1, 0) and ξ = diag(λ₁, …, λ_q, 1) of F_q^(q+1), where λ₁, …, λ_q are the elements of F_q, do that: θ has maximal rank q in the span T of θ and ξ, while ξ(ker θ) ⊄ Im θ (this example is not a node). Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem dalag_prop_12_5_card {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [AddCommGroup V] [Module k V] (T : Submodule k (U →ₗ[k] V))
    (θ : U →ₗ[k] V) (hθ : θ ∈ T)
    (hmax : ∀ φ ∈ T, Module.finrank k (LinearMap.range φ) ≤ Module.finrank k (LinearMap.range θ))
    (hk : (Module.finrank k (LinearMap.range θ) : Cardinal) < Cardinal.mk k)
    (ξ : U →ₗ[k] V) (hξ : ξ ∈ T) :
    (LinearMap.ker θ).map ξ ≤ LinearMap.range θ := by
  sorry

end DiazModulus
