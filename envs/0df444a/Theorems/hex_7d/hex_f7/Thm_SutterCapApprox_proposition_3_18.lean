-- Prove2me | Theorems.hex_7d.hex_f7.Thm_SutterCapApprox_proposition_3_18
-- name    : SutterCapApprox.proposition_3_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:24.207204+00:00
-- url     : https://prove2.me/theorems/7df7874c-44df-5899-afb5-33cac9a29b77
-- title:
--   Proposition 3.18 (corrected: input alphabet an interval $[a,b]$): error bound (38) for Algorithm 2 with an inexact gradient oracle
-- statement:
--   Let $0\le a<b$, $R=[a,b]$, $x\mapsto\rho_x$ $L$-Lipschitz in trace norm with density-matrix values and $\gamma>0$ (Assumptions 3.6, 3.9(ii)), $D:=M\log(\gamma^{-1}\vee e)$ the radius of $\Lambda$, $\nu>0$, $\delta>0$, $\lambda_0\in H^M$ and $k\ge1$. For an oracle $\lambda\mapsto\nabla\tilde G_\nu(\lambda)\in H^M$ with $\|\nabla\tilde G_\nu(\lambda)-\nabla G_\nu(\lambda)\|_{op}\le\delta$ for all $\lambda\in\Lambda$, after $k$ iterations of Algorithm 2 ($L_\nu=2+1/\nu$)
--   $$F(\lambda_k)+G(\lambda_k)-C_{cq,S}(W)\le\Big(2+\frac1\nu\Big)\frac{D^2}{2k}+\iota(\nu)+2\delta D,\tag{38}$$
--   with $\iota$ of Lemma 3.11 and $C_{cq,S}(W)$ the value (22); this holds (a) with an input constraint given by an $L_s$-Lipschitz cost with $\min_Rs<S<\max_Rs$ and (b) without one.
--
--   Differences from the source:
--   - correction: R a compact subset of ℝ_{≥0} (p. 10) → R = [a, b] with 0 ≤ a < b, υ = b − a; reason: Lemma 3.11's ι is built from densities concentrated on a short interval around a maximizer of f_λ, which needs an interval; with Leb(R) = 0 there are no densities (D(R) = ∅) and (22)-(29) are void. Excluded cases: compact R of measure zero or with gaps
--   - reading: Section 3 with input constraint (18) (and Remarks 3.12, 3.17 without one); T₁, T₂ of Lemma 3.11 → two clauses: (a) a Lipschitz cost s with min_R s < S < max_R s (so s̲ < 0 < s̄ and T₁, T₂ are finite) and T₁, T₂ of Lemma 3.11; (b) no constraint (s = 0, S = 0) with T₁ = L_f υ, T₂ = 0 as in (43); reason: T₁, T₂ divide by −s̲ and s̄, which must be nonzero; (43) gives the unconstrained values
--   - encoding: ν < T₁/(1 − T₂) or T₂ > 1 → ν (1 − T₂) < T₁ or T₂ > 1; reason: equivalent for T₂ < 1; for T₂ ≥ 1 the first case applies in both readings since T₁ > 0 (avoids Lean's T₁/0 = 0)
--   - encoding: υ = ∫_R dx → b − a; reason: Lebesgue measure of [a, b]
--   - encoding: Assumption 3.2 on s → not stated; reason: implied by Assumption 3.9(i): a Lipschitz s on compact R is continuous, hence bounded below and lower semicontinuous, and K = (min_R s)·1 works in finite dimension
--   - encoding: F(λ_k) + G(λ_k) − C_cq,S(W) ≤ b → F(λ_k) + G(λ_k) ≤ C_cq,S(W) + b in EReal, C_cq,S(W) the EReal value (22); reason: C_cq,S(W) is finite under the hypotheses, so the two forms agree
--   - reading: 'an oracle providing an approximation ∇̃G_ν(λ)' with error ≤ δ for any λ ∈ Λ → any map H^M → H^M (Hermitian values) with ‖∇̃G_ν(λ) − ∇G_ν(λ)‖_op ≤ δ on Λ; reason: approximations of a gradient in H^M; the error bound is required on Λ as printed
--   - reading: 'after k iterations' (38) divides by k → k ≥ 1; reason: the bound is undefined at k = 0
--   - reading: 'Choose some λ_0 ∈ H^M' → the statement holds for every Hermitian starting point λ_0; reason: as printed; Nesterov's analysis [6] starts at the prox-center λ_0 = 0 (see MODERATION_NOTES)
--   - encoding: p^λ_ν, 'the analytical solution in (28)' → a maximizer of (27) chosen by Classical.epsilon; reason: under the hypotheses the maximizer exists and is unique up to null sets (Proposition 3.15), and the integrals using it do not depend on the representative
--   - encoding: G_ν(λ) = max over p ∈ D(R) with ⟨p, s⟩ = S (27) → supremum over those densities with p log p integrable on R; reason: a density with ∫ p log p = +∞ has h(p) = −∞ and never attains the maximum; Lean's integral of a non-integrable function is 0
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Proposition 3.18, p. 15

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Proposition 3.18, arXiv:1407.8202v1, p. 15. For every `ν > 0`, after `k` iterations of
Algorithm 2 (with an oracle `∇̃G_ν`, `‖∇̃G_ν(λ) − ∇G_ν(λ)‖_op ≤ δ` for all `λ ∈ Λ`),
`F(λ_k) + G(λ_k) − C_cq,S(W) ≤ (2 + 1/ν) D²/(2k) + ι(ν) + 2δD` (38), with `ι` of Lemma 3.11 and
`D = M log(γ⁻¹ ∨ e)`; `C_cq,S(W)` is the value (22). Both cases of Lemma 3.11 (with and without
an input constraint). -/
theorem proposition_3_18 {M : ℕ} (hM : 1 ≤ M) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ Set.Icc a b, SuperaddPerm.IsDensity (ρ x))
    (hγ : 0 < gammaR ρ (Set.Icc a b)) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x1 ∈ Set.Icc a b, ∀ x2 ∈ Set.Icc a b,
      SuperaddPerm.traceNorm (ρ x1 - ρ x2) ≤ L * |x1 - x2|)
    (ν : ℝ) (hν : 0 < ν) (δ : ℝ) (hδ : 0 < δ)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (hlam0 : lam0.IsHermitian) (k : ℕ) (hk : 1 ≤ k) :
    let R := Set.Icc a b
    let D := lamRadius M (gammaR ρ R)
    let Lf := lipF M (gammaR ρ R) L
    let υ := b - a
    (∀ (s : ℝ → ℝ) (Ls S : ℝ), 0 ≤ Ls →
      (∀ x1 ∈ R, ∀ x2 ∈ R, |s x1 - s x2| ≤ Ls * |x1 - x2|) →
      sMinOn s R < S → S < sMaxOn s R →
      ∀ oracle : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ,
        (∀ lam, (oracle lam).IsHermitian) →
        (∀ lam ∈ LamBall M D,
          SuperaddPerm.opNorm (oracle lam - gradGnuC ρ R s S ν lam) ≤ δ) →
        let lamk := alg2Lam (fun lam => gradF lam + oracle lam) (2 + 1 / ν) D lam0 k
        ((Fdual lamk + Gcont ρ R s S lamk : ℝ) : EReal) ≤ capDens ρ R s S +
          (((2 + 1 / ν) * D ^ 2 / (2 * k) +
            iota (T1con Lf Ls υ (-S + sMinOn s R) (-S + sMaxOn s R))
              (T2con Ls υ (-S + sMinOn s R) (-S + sMaxOn s R)) ν + 2 * δ * D : ℝ) : EReal)) ∧
    (∀ oracle : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ,
        (∀ lam, (oracle lam).IsHermitian) →
        (∀ lam ∈ LamBall M D,
          SuperaddPerm.opNorm (oracle lam - gradGnuC ρ R (fun _ => 0) 0 ν lam) ≤ δ) →
        let lamk := alg2Lam (fun lam => gradF lam + oracle lam) (2 + 1 / ν) D lam0 k
        ((Fdual lamk + Gcont ρ R (fun _ => 0) 0 lamk : ℝ) : EReal) ≤
          capDens ρ R (fun _ => 0) 0 +
          (((2 + 1 / ν) * D ^ 2 / (2 * k) + iota (Lf * υ) 0 ν + 2 * δ * D : ℝ) : EReal)) := by sorry

end SutterCapApprox
