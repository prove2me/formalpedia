-- Prove2me | Theorems.hex_cb.hex_69.Thm_SutterCapApprox_lemma_3_11
-- name    : SutterCapApprox.lemma_3_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:44.923541+00:00
-- url     : https://prove2.me/theorems/cb699bce-4a42-50de-9dc0-5cec48316bea
-- title:
--   Lemma 3.11 (corrected: input alphabet an interval $[a,b]$): the explicit $\iota$ with $G_\nu\le G\le G_\nu+\iota(\nu)$ on $\Lambda$
-- statement:
--   Let $0\le a<b$, $R=[a,b]$, $\upsilon=b-a$, $x\mapsto\rho_x$ a map from $R$ to the density matrices on $\mathbb C^M$ with $\gamma=\min_R\min\operatorname{spec}\rho_x>0$ (Assumption 3.6), $L$-Lipschitz in trace norm (Assumption 3.9(ii)), $L_f$ as in Lemma 3.10, and $\nu>0$. A possible choice of the function $\iota$ in (29), $G_\nu(\lambda)\le G(\lambda)\le G_\nu(\lambda)+\iota(\nu)$ for all $\lambda\in\Lambda$, is
--   $$\iota(\nu)=\begin{cases}\nu\big(\log(\frac{T_1}\nu+T_2)+1\big),&\nu<\frac{T_1}{1-T_2}\text{ or }T_2>1,\\\nu,&\text{otherwise,}\end{cases}$$
--   where (a) with an input constraint given by an $L_s$-Lipschitz cost $s$ (Assumption 3.9(i)) and $\min_Rs<S<\max_Rs$: $T_1:=L_f\upsilon+2L_fL_s\upsilon^2(\frac1{-\underline s}\vee\frac1{\bar s})$, $T_2:=L_s\upsilon(\underline\mu\vee\bar\mu)$, $\underline\mu:=\frac2{-\underline s}\log(\frac{2L_s\upsilon}{-\underline s}\vee1)$, $\bar\mu:=\frac2{\bar s}\log(\frac{2L_s\upsilon}{\bar s}\vee1)$, $\underline s:=-S+\min_Rs$, $\bar s:=-S+\max_Rs$; (b) without an input constraint: $T_1=L_f\upsilon$, $T_2=0$ (the paper's (43)).
--
--   Differences from the source:
--   - correction: R a compact subset of ℝ_{≥0} (p. 10) → R = [a, b] with 0 ≤ a < b, υ = b − a; reason: Lemma 3.11's ι is built from densities concentrated on a short interval around a maximizer of f_λ, which needs an interval; with Leb(R) = 0 there are no densities (D(R) = ∅) and (22)-(29) are void. Excluded cases: compact R of measure zero or with gaps
--   - reading: Section 3 with input constraint (18) (and Remarks 3.12, 3.17 without one); T₁, T₂ of Lemma 3.11 → two clauses: (a) a Lipschitz cost s with min_R s < S < max_R s (so s̲ < 0 < s̄ and T₁, T₂ are finite) and T₁, T₂ of Lemma 3.11; (b) no constraint (s = 0, S = 0) with T₁ = L_f υ, T₂ = 0 as in (43); reason: T₁, T₂ divide by −s̲ and s̄, which must be nonzero; (43) gives the unconstrained values
--   - encoding: ν < T₁/(1 − T₂) or T₂ > 1 → ν (1 − T₂) < T₁ or T₂ > 1; reason: equivalent for T₂ < 1; for T₂ ≥ 1 the first case applies in both readings since T₁ > 0 (avoids Lean's T₁/0 = 0)
--   - encoding: υ = ∫_R dx → b − a; reason: Lebesgue measure of [a, b]
--   - encoding: G_ν(λ) = max over p ∈ D(R) with ⟨p, s⟩ = S (27) → supremum over those densities with p log p integrable on R; reason: a density with ∫ p log p = +∞ has h(p) = −∞ and never attains the maximum; Lean's integral of a non-integrable function is 0
--   - encoding: Assumption 3.2 on s → not stated; reason: implied by Assumption 3.9(i): a Lipschitz s on compact R is continuous, hence bounded below and lower semicontinuous, and K = (min_R s)·1 works in finite dimension
--   - encoding: Assumption 3.6 (standing from p. 12) → hypothesis 0 < γ; reason: γ enters L_f and Λ
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 3.11, p. 13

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

/-- Lemma 3.11 ([16]), arXiv:1407.8202v1, p. 13. Under Assumptions 3.6 and 3.9, on
`R = [a, b]` with `υ = ∫_R dx = b − a`, a possible choice of `ι` in (29),
`G_ν(λ) ≤ G(λ) ≤ G_ν(λ) + ι(ν)` for all `λ ∈ Λ`, is `ι(ν) = ν (log(T₁/ν + T₂) + 1)` if
`ν < T₁/(1 − T₂)` or `T₂ > 1`, and `ι(ν) = ν` otherwise, where
(a) with an input constraint, `min_R s < S < max_R s`: `T₁ = L_f υ + 2 L_f L_s υ² (1/(−s̲) ∨ 1/s̄)`,
`T₂ = L_s υ (µ̲ ∨ µ̄)`, `µ̲ = (2/(−s̲)) log(2L_sυ/(−s̲) ∨ 1)`, `µ̄ = (2/s̄) log(2L_sυ/s̄ ∨ 1)`,
`s̲ = −S + min_R s`, `s̄ = −S + max_R s`;
(b) without an input constraint (`s = 0`, `S = 0`): `T₁ = L_f υ`, `T₂ = 0` (the paper's (43)). -/
theorem lemma_3_11 {M : ℕ} (hM : 1 ≤ M) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ Set.Icc a b, SuperaddPerm.IsDensity (ρ x))
    (hγ : 0 < gammaR ρ (Set.Icc a b)) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x1 ∈ Set.Icc a b, ∀ x2 ∈ Set.Icc a b,
      SuperaddPerm.traceNorm (ρ x1 - ρ x2) ≤ L * |x1 - x2|)
    (ν : ℝ) (hν : 0 < ν) :
    let R := Set.Icc a b
    let Λ := LamBall M (lamRadius M (gammaR ρ R))
    let Lf := lipF M (gammaR ρ R) L
    let υ := b - a
    (∀ (s : ℝ → ℝ) (Ls S : ℝ), 0 ≤ Ls →
      (∀ x1 ∈ R, ∀ x2 ∈ R, |s x1 - s x2| ≤ Ls * |x1 - x2|) →
      sMinOn s R < S → S < sMaxOn s R →
      ∀ lam ∈ Λ, GnuC ρ R s S ν lam ≤ Gcont ρ R s S lam ∧
        Gcont ρ R s S lam ≤ GnuC ρ R s S ν lam +
          iota (T1con Lf Ls υ (-S + sMinOn s R) (-S + sMaxOn s R))
            (T2con Ls υ (-S + sMinOn s R) (-S + sMaxOn s R)) ν) ∧
    (∀ lam ∈ Λ, GnuC ρ R (fun _ => 0) 0 ν lam ≤ Gcont ρ R (fun _ => 0) 0 lam ∧
      Gcont ρ R (fun _ => 0) 0 lam ≤ GnuC ρ R (fun _ => 0) 0 ν lam + iota (Lf * υ) 0 ν) := by sorry

end SutterCapApprox
