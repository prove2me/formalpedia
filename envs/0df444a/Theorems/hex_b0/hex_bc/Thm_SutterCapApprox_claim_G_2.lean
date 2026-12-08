-- Prove2me | Theorems.hex_b0.hex_bc.Thm_SutterCapApprox_claim_G_2
-- name    : SutterCapApprox.claim_G_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:16.213274+00:00
-- url     : https://prove2.me/theorems/b0bce539-9510-5401-8168-08645790c56c
-- title:
--   Claim G.2 (corrected: $T(\lambda)$ normalized by $\mathrm{Leb}(R)$): $\mathbb P[\|T_n(\lambda)-T(\lambda)\|_{op}\ge t]\le M\exp(-t^2n/72)$
-- statement:
--   In Appendix G's setting, let $X_1,\dots,X_n$ ($n\ge1$) be i.i.d. uniform on $R$, $T_n(\lambda)=\frac1n\sum_i2^{g_\lambda(X_i)/\nu}(\rho_{X_i}-\rho_{x^\star})$ and $T(\lambda)=\mathbb E[T_n(\lambda)]=\frac1{\mathrm{Leb}(R)}\int_R2^{g_\lambda(x)/\nu}(\rho_x-\rho_{x^\star})\,dx$. Then for every $t\ge0$,
--   $$\mathbb P\big[\|T_n(\lambda)-T(\lambda)\|_{op}\ge t\big]\le M\exp\Big(-\frac{t^2n}{72}\Big).$$
--
--   Differences from the source:
--   - correction: T(λ) := ∫_R 2^{g_λ(x)/ν}(ρ_x^⊤ − ρ_{x⋆}^⊤) dx → T(λ) := (1/Leb(R)) ∫_R 2^{g_λ(x)/ν}(ρ_x − ρ_{x⋆}) dx = E[T_n(λ)]; reason: false as printed: for uniform samples E[T_n] = T/Leb(R) with Leb(R) = 2π^{2N−2} ≠ 1, so by the law of large numbers ‖T_n − T‖_op → ‖T‖_op (1 − 1/Leb(R)) > 0 whenever T(λ) ≠ 0, contradicting the exponential bound for large n; McDiarmid's inequality [36, Cor. 7.5] used in the proof concentrates T_n around its mean. Excluded cases: none (the statement is about the mean)
--   - reading: i.i.d. random variables X_i uniformly distributed on R (stated with (47), p. 21) → X_i measurable, mutually independent, each with law uniform on R, on a probability space (Ω, P); reason: the probability space is left implicit in the paper
--   - encoding: transposes ρ_x^⊤ (entrywise derivatives in (37) and Appendix G) → no transposes (gradients for Re tr A†B); reason: operator norms and the Loewner order are invariant under transposing both sides
--   - reading: Appendix G's standing setting (λ ∈ Λ, ν > 0, Assumption 4.2, ρ_x = Φ(E(x))) → explicit hypotheses; reason: the claims are stated inside the proof of Lemma 4.10
--   - encoding: P[event] ≤ M exp(…) → P {ω | …} ≤ ENNReal.ofReal (M exp(…)); reason: probability of the event (outer measure if not measurable, which only strengthens the bound)
--   - encoding: a family {Φ}_{N,M} of channels B(H_A) → B(H_B), N = dim H_A, M = dim H_B → one linear CPTP map Φ : M_N(ℂ) → M_M(ℂ) (WildeQIT.EntBreaking.IsQuantumChannel) for every N ≥ 2, M ≥ 1; reason: the claim is made for each member of the family; N ≥ 2 is needed for the encoder of Remark 4.1
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim G.2 (proof of Lemma 4.10), p. 33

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

/-- Claim G.2 (proof of Lemma 4.10, corrected), arXiv:1407.8202v1, p. 33. For `X₁, …, X_n`
i.i.d. uniform on `R` and every `t ≥ 0`, `P[‖T_n(λ) − T(λ)‖_op ≥ t] ≤ M exp(−t²n/72)`, where
`T(λ) = E[T_n(λ)] = (1/Leb(R)) ∫_R 2^{g_λ(x)/ν} (ρ_x − ρ_{x⋆}) dx` (the printed `T(λ)` omits
`1/Leb(R)`). -/
theorem claim_G_2 {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (hγ : 0 < gammaM Φ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (hlam : lam ∈ LamBall M (lamRadius M (gammaM Φ)))
    (ν : ℝ) (hν : 0 < ν) (xstar : EncParam N)
    (hxstar : xstar ∈ encR N ∧ ∀ x ∈ encR N, fLam Φ lam x ≤ fLam Φ lam xstar)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → EncParam N) (hXm : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hunif : ∀ i, pdf.IsUniform (X i) (encR N) P)
    (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ SuperaddPerm.opNorm (Tn Φ ν lam xstar (fun i => X i ω) - Tmean Φ ν lam xstar)}
      ≤ ENNReal.ofReal ((M : ℝ) * Real.exp (-(t ^ 2 * n) / 72)) := by sorry

end SutterCapApprox
