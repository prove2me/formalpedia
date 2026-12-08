-- Prove2me | Theorems.hex_d9.hex_b5.Thm_SutterCapApprox_lemma_4_14
-- name    : SutterCapApprox.lemma_4_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:45.158483+00:00
-- url     : https://prove2.me/theorems/d9b52757-5c9f-52a8-87e8-96af2b26376e
-- title:
--   Lemma 4.14: importance sampling, $\mathbb P[\|\nabla G_\nu(\lambda)-Z_n\|_{op}\ge t]\le M\exp(-t^2n/32)$
-- statement:
--   Let $N\ge2$, $M\ge1$, $\Phi$ a quantum channel, $\lambda\in H^M$, $\nu>0$, and $X_1,\dots,X_n$ i.i.d. with density $Q(x)=2^{f_\lambda(x)/\nu}/\int_R2^{f_\lambda/\nu}$ on $R$; $Z_n:=\frac1n\sum_i\Phi(E(X_i))$. For every $t\ge0$ and $n\in\mathbb N$, $\mathbb P[\|\nabla G_\nu(\lambda)-Z_n\|_{op}\ge t]\le M\exp(-t^2n/32)$, with $\nabla G_\nu(\lambda)=\mathbb E_Q[\Phi(E(x))]$ the gradient (37).
--
--   Differences from the source:
--   - reading: i.i.d. random variables according to the density Q → X_i measurable, mutually independent, each with law Q(x) dx on R, on a probability space (Ω, P); reason: the probability space is left implicit
--   - encoding: n ∈ ℕ → every n including n = 0; reason: at n = 0 Lean's 1/0 = 0 gives Z₀ = 0 and the bound M ≥ 1 is trivial
--   - encoding: transposes ρ_x^⊤ (entrywise derivatives in (37) and Appendix G) → no transposes (gradients for Re tr A†B); reason: operator norms and the Loewner order are invariant under transposing both sides
--   - encoding: P[event] ≤ M exp(…) → P {ω | …} ≤ ENNReal.ofReal (M exp(…)); reason: probability of the event (outer measure if not measurable, which only strengthens the bound)
--   - encoding: a family {Φ}_{N,M} of channels B(H_A) → B(H_B), N = dim H_A, M = dim H_B → one linear CPTP map Φ : M_N(ℂ) → M_M(ℂ) (WildeQIT.EntBreaking.IsQuantumChannel) for every N ≥ 2, M ≥ 1; reason: the claim is made for each member of the family; N ≥ 2 is needed for the encoder of Remark 4.1
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 4.14, p. 22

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

/-- Lemma 4.14, arXiv:1407.8202v1, p. 22. Let `X₁, …, X_n` be i.i.d. with the density
`Q(x) = 2^{f_λ(x)/ν} / ∫_R 2^{f_λ/ν}` on `R` and `Z_n := (1/n) ∑ᵢ Φ(E(Xᵢ))`. For every `t ≥ 0` and
`n ∈ ℕ`, `P[‖∇G_ν(λ) − Z_n‖_op ≥ t] ≤ M exp(−t²n/32)`. -/
theorem lemma_4_14 {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (hlam : lam.IsHermitian) (ν : ℝ) (hν : 0 < ν)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Fin n → Ω → EncParam N) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P)
    (hlaw : ∀ i, Measure.map (X i) P =
      volume.withDensity (fun x => ENNReal.ofReal (Qdens Φ ν lam x)))
    (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ SuperaddPerm.opNorm (gradG4 Φ ν lam - Zn Φ (fun i => X i ω))}
      ≤ ENNReal.ofReal ((M : ℝ) * Real.exp (-(t ^ 2 * n) / 32)) := by sorry

end SutterCapApprox
