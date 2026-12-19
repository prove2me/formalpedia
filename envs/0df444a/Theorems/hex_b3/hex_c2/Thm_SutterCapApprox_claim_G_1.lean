-- Prove2me | Theorems.hex_b3.hex_c2.Thm_SutterCapApprox_claim_G_1
-- name    : SutterCapApprox.claim_G_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:04.691105+00:00
-- url     : https://prove2.me/theorems/b3c2244a-69b1-53f3-b5ce-439f0c2bcb70
-- title:
--   Claim G.1: bounded differences $(f(x)-f(x'))^2\preccurlyeq(3/n)^2I$ for Appendix G's sample mean
-- statement:
--   In Appendix G's setting — $N\ge2$, $M\ge1$, a channel $\Phi$ with Assumption 4.2, $\lambda\in\Lambda$, $\nu>0$, $\rho_x=\Phi(E(x))$, $x^\star$ a maximizer of $f_\lambda$ on $R$ and $g_\lambda=f_\lambda-f_\lambda(x^\star)\le0$ — the function $f(x_1,\dots,x_n):=\frac1n\sum_{i=1}^n2^{g_\lambda(x_i)/\nu}(\rho_{x_i}-\rho_{x^\star})$ on $R^n$, $n\ge1$, satisfies the bounded difference assumption
--   $$\sup_{x_1,\dots,x_n,x_i'}\big(f(x_1,\dots,x_i,\dots,x_n)-f(x_1,\dots,x_{i-1},x_i',x_{i+1},\dots,x_n)\big)^2\preccurlyeq\operatorname{diag}\Big(\frac3n,\dots,\frac3n\Big)^2\quad\text{for all }i=1,\dots,n.$$
--
--   Differences from the source:
--   - encoding: transposes ρ_x^⊤ (entrywise derivatives in (37) and Appendix G) → no transposes (gradients for Re tr A†B); reason: operator norms and the Loewner order are invariant under transposing both sides
--   - reading: Appendix G's standing setting (λ ∈ Λ, ν > 0, Assumption 4.2, ρ_x = Φ(E(x))) → explicit hypotheses; reason: the claims are stated inside the proof of Lemma 4.10
--   - encoding: sup over x₁, …, x_n, x′ᵢ of the squares ≼ diag(3/n)² → every such square ≼ (3/n)² I; reason: a family is bounded above in the Loewner order by C iff each member is
--   - encoding: g_λ = f_λ − f_λ(x⋆) → f_λ − sup_R f_λ, with x⋆ a hypothesis-given maximizer; reason: equal, since f_λ(x⋆) = max_R f_λ
--   - encoding: a family {Φ}_{N,M} of channels B(H_A) → B(H_B), N = dim H_A, M = dim H_B → one linear CPTP map Φ : M_N(ℂ) → M_M(ℂ) (WildeQIT.EntBreaking.IsQuantumChannel) for every N ≥ 2, M ≥ 1; reason: the claim is made for each member of the family; N ≥ 2 is needed for the encoder of Remark 4.1
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim G.1 (proof of Lemma 4.10), p. 32

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Claim G.1 (proof of Lemma 4.10), arXiv:1407.8202v1, p. 32. In Appendix G's setting
(`ρ_x = Φ(E(x))`, `x⋆` a maximizer of `f_λ` on `R`, `g_λ = f_λ − f_λ(x⋆) ≤ 0`), the function
`f(x₁, …, x_n) = (1/n) ∑ᵢ 2^{g_λ(xᵢ)/ν} (ρ_{xᵢ} − ρ_{x⋆})` satisfies the bounded difference
assumption `sup (f(x₁, …, xᵢ, …, x_n) − f(x₁, …, x′ᵢ, …, x_n))² ≼ diag(3/n, …, 3/n)²`. -/
theorem claim_G_1 {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (hγ : 0 < gammaM Φ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (hlam : lam ∈ LamBall M (lamRadius M (gammaM Φ)))
    (ν : ℝ) (hν : 0 < ν) (xstar : EncParam N)
    (hxstar : xstar ∈ encR N ∧ ∀ x ∈ encR N, fLam Φ lam x ≤ fLam Φ lam xstar)
    (n : ℕ) (hn : 1 ≤ n) (xs : Fin n → EncParam N) (hxs : ∀ j, xs j ∈ encR N)
    (i : Fin n) (x' : EncParam N) (hx' : x' ∈ encR N) :
    let D := Tn Φ ν lam xstar xs - Tn Φ ν lam xstar (Function.update xs i x')
    (((3 / (n : ℝ)) ^ 2) • (1 : Matrix (Fin M) (Fin M) ℂ) - D * D).PosSemidef := by sorry

end SutterCapApprox
