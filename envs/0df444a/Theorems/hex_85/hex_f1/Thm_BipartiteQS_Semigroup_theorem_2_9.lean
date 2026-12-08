-- Prove2me | Theorems.hex_85.hex_f1.Thm_BipartiteQS_Semigroup_theorem_2_9
-- name    : BipartiteQS.Semigroup.theorem_2_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:11.585168+00:00
-- url     : https://prove2.me/theorems/85f1b08f-a926-54a4-992a-c6d4b0abee02
-- title:
--   Theorem 2.9 (Borel–Weil) — $U_\lambda^\star\cong P(GL(\mathbb C^d))_\lambda$ via $\langle\alpha|\mapsto\langle\alpha|U(g)|v\rangle$
-- statement:
--   Let $U_\lambda$ be an irreducible regular representation of $GL(\mathbb C^d)$ on $\mathbb C^n$ with highest weight $\lambda$ and highest weight vector $|v\rangle\ne0$, i.e. $U_\lambda(b)|v\rangle=\lambda(b)|v\rangle$ for all $b\in B(\mathbb C^d)$ (2.18), where $\lambda(b)=b_{11}^{\lambda_1}\cdots b_{dd}^{\lambda_d}$. Let $P(GL(\mathbb C^d))_\lambda$ be the space of $f\in P(GL(\mathbb C^d))$ with $f(gb)=\lambda(b)f(g)$ for all $b\in B(\mathbb C^d)$ (2.19). Then $U_\lambda^\star\cong P(GL(\mathbb C^d))_\lambda$ by the map $\langle\alpha|\mapsto f_\alpha(g)=\langle\alpha|U(g)|v\rangle$ (2.20): every $f_\alpha$ lies in $P(GL(\mathbb C^d))_\lambda$, the map is injective, every element of $P(GL(\mathbb C^d))_\lambda$ is some $f_\alpha$, and $f_{U^\star(g)\alpha}(h)=f_\alpha(g^{-1}h)$, i.e. the map intertwines the dual action with the action $(gf)(h)=f(g^{-1}h)$.
--
--   Differences from the source:
--   - generalization: highest weight λ with λ_d ≥ 0 (p. 41: 'with λ_d ≥ 0') → λ ∈ ℤ^d, λ(b) = ∏ᵢ b_ii^{λᵢ} with integer powers; reason: P(GL) contains det⁻¹, and the theorem holds for every irreducible rational representation; it specializes to λ_d ≥ 0
--   - reading: irreducible representation of GL(ℂ^d) with highest weight λ and highest weight vector |v⟩ → a homomorphism GL(ℂ^d) → M_n(ℂ) with entries in P(GL(ℂ^d)) (regular), irreducible, with v ≠ 0 and U(b)v = λ(b)v for all upper-triangular b; reason: the U_λ of the thesis are the polynomial representations of §1.3 (entries polynomial in g); (2.18) is how the page characterises the highest weight vector; regularity is needed for f_α ∈ P(GL)
--   - reading: U⋆_λ ≅ P(GL(ℂ^d))_λ, with the stated action and isomorphism (2.20) → f_α ∈ P_λ for all α, α ↦ f_α injective and onto P_λ, and f_{α U(g⁻¹)}(h) = f_α(g⁻¹h); reason: the theorem names the map (2.20) as the isomorphism and the action on P_λ; the map is linear in α by definition
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.9, p. 41

import Mathlib
import Definitions.hex_de.hex_15.Def_BipartiteQS_Semigroup_AlgGroups

set_option autoImplicit false

namespace BipartiteQS.Semigroup

open Matrix

/-- **Theorem 2.9 (Borel–Weil theorem)** (p. 41). Let `U_λ` be an irreducible (regular)
representation of `GL(ℂ^d)` on `ℂ^n` with highest weight `λ` and highest weight vector `|v⟩`:
`U_λ(b)|v⟩ = λ(b)|v⟩` for all `b ∈ B(ℂ^d)` (2.18). Then `U⋆_λ ≅ P(GL(ℂ^d))_λ` by the map
`⟨α| ↦ f_α(g) = ⟨α|U(g)|v⟩` (2.20): every `f_α` lies in `P(GL(ℂ^d))_λ`, the map is injective and
onto `P(GL(ℂ^d))_λ`, and it intertwines the dual action with `(g f)(h) = f(g⁻¹ h)`. -/
theorem theorem_2_9 {d n : ℕ} (ρ : GLd d →* Matrix (Fin n) (Fin n) ℂ)
    (hreg : IsRegularRep ρ) (hirr : IsIrreducibleMatRep ρ)
    (la : Fin d → ℤ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (hhw : ∀ b : GLd d, IsBorel b → ρ b *ᵥ v = weightChar la b • v) :
    (∀ α : Fin n → ℂ, bwMap ρ v α ∈ borelWeilSpace la) ∧
      Function.Injective (bwMap ρ v) ∧
      (∀ f ∈ borelWeilSpace la, ∃ α : Fin n → ℂ, bwMap ρ v α = f) ∧
      ∀ (g h : GLd d) (α : Fin n → ℂ), bwMap ρ v (α ᵥ* ρ g⁻¹) h = bwMap ρ v α (g⁻¹ * h) := by sorry

end BipartiteQS.Semigroup
