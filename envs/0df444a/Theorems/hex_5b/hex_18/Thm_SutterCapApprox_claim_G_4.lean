-- Prove2me | Theorems.hex_5b.hex_18.Thm_SutterCapApprox_claim_G_4
-- name    : SutterCapApprox.claim_G_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:46.540272+00:00
-- url     : https://prove2.me/theorems/5b183fb1-a8a6-5f9b-acb8-a4578ea86f25
-- title:
--   Claim G.4: $\min_\Lambda\bar S(\lambda)^4/576\ge K_{N,M}$ and $\mathbb P[\|\nabla G_\nu-\nabla\tilde G_\nu\|_{op}\ge t]\le M\exp(-K_{N,M}t^2n)$ for $t\le\bar S(\lambda)/2$
-- statement:
--   Let $N\ge2$, $M\ge1$, $\Phi$ a channel with Assumption 4.2, $\nu>0$, $\bar S(\lambda)=\int_R2^{g_\lambda(x)/\nu}dx$ and $K_{N,M}:=\frac1{576}2^{-4\sqrt NL_{N,M}/\nu}$. Then $\min_{\lambda\in\Lambda}\frac{\bar S(\lambda)^4}{576}\ge K_{N,M}$, and for every $\lambda\in\Lambda$, every $n\ge1$, i.i.d. $X_1,\dots,X_n$ uniform on $R$ and every $t\in[0,\bar S(\lambda)/2]$,
--   $$\mathbb P\big[\|\nabla G(\lambda)-\nabla\tilde G(\lambda)\|_{op}\ge t\big]\le M\exp(-K_{N,M}t^2n),$$
--   with $\nabla G=\nabla G_\nu$ the gradient (37) and $\nabla\tilde G=\nabla\tilde G_\nu$ the estimator (47).
--
--   Differences from the source:
--   - encoding: min_{λ ∈ Λ} S̄(λ)⁴/576 ≥ K_{N,M} → K_{N,M} ≤ S̄(λ)⁴/576 for every λ ∈ Λ; reason: a minimum is ≥ K iff every value is
--   - reading: the probability bound (λ, n and the samples implicit) → for every λ ∈ Λ, n ≥ 1 and i.i.d. X_i uniform on R; reason: the setting of (47) and Lemma 4.10
--   - encoding: ∇G, ∇̃G (no ν subscript) → ∇G_ν of (37) and ∇̃G_ν of (47); reason: Appendix G's notation for the same objects
--   - encoding: transposes ρ_x^⊤ (entrywise derivatives in (37) and Appendix G) → no transposes (gradients for Re tr A†B); reason: operator norms and the Loewner order are invariant under transposing both sides
--   - encoding: P[event] ≤ M exp(…) → P {ω | …} ≤ ENNReal.ofReal (M exp(…)); reason: probability of the event (outer measure if not measurable, which only strengthens the bound)
--   - encoding: a family {Φ}_{N,M} of channels B(H_A) → B(H_B), N = dim H_A, M = dim H_B → one linear CPTP map Φ : M_N(ℂ) → M_M(ℂ) (WildeQIT.EntBreaking.IsQuantumChannel) for every N ≥ 2, M ≥ 1; reason: the claim is made for each member of the family; N ≥ 2 is needed for the encoder of Remark 4.1
--   - encoding: γ_M = min_{ρ ∈ D(H_A)} min spec Φ(ρ) → real infimum over density matrices; reason: the set of density matrices is compact and the map continuous, so the infimum is the minimum
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim G.4 (proof of Lemma 4.10), p. 33

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
open Matrix MeasureTheory ProbabilityTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Claim G.4 (proof of Lemma 4.10), arXiv:1407.8202v1, p. 33. With
`K_{N,M} := (1/576) 2^{−4√N L_{N,M}/ν}`: `min_{λ ∈ Λ} S̄(λ)⁴/576 ≥ K_{N,M}`, and for
`t ∈ [0, S̄(λ)/2]`, `P[‖∇G(λ) − ∇̃G(λ)‖_op ≥ t] ≤ M exp(−K_{N,M} t² n)`, where
`S̄(λ) = ∫_R 2^{g_λ(x)/ν} dx`, `∇G = ∇G_ν` is (37) and `∇̃G = ∇̃G_ν` is the uniform-sampling
estimator (47) with `X₁, …, X_n` i.i.d. uniform on `R`. -/
theorem claim_G_4 {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (hγ : 0 < gammaM Φ)
    (ν : ℝ) (hν : 0 < ν) :
    let Λ := LamBall M (lamRadius M (gammaM Φ))
    let K := KNM N (lipNM N M (gammaM Φ)) ν
    (∀ lam ∈ Λ, K ≤ Sbar Φ ν lam ^ 4 / 576) ∧
    ∀ lam ∈ Λ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (X : Fin n → Ω → EncParam N), 1 ≤ n → (∀ i, Measurable (X i)) →
      iIndepFun X P → (∀ i, pdf.IsUniform (X i) (encR N) P) →
      ∀ t : ℝ, 0 ≤ t → t ≤ Sbar Φ ν lam / 2 →
        P {ω | t ≤ SuperaddPerm.opNorm (gradG4 Φ ν lam - estUnif Φ ν lam (fun i => X i ω))}
          ≤ ENNReal.ofReal ((M : ℝ) * Real.exp (-(K * t ^ 2 * n))) := by sorry

end SutterCapApprox
