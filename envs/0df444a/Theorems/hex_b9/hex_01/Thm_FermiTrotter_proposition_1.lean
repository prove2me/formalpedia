-- Prove2me | Theorems.hex_b9.hex_01.Thm_FermiTrotter_proposition_1
-- name    : FermiTrotter.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:22.064427+00:00
-- url     : https://prove2.me/theorems/b901ac59-4024-5a0a-8c4f-19ba3277022f
-- title:
--   Proposition 1 — commutator representation (21) of the Trotter error with $\int\!\int|a|=O(t^{p+1})$
-- statement:
--   Let $p\ge1$ and let $S_p$ be a two-term product formula. There are a finite range of $j$, coefficient functions $a_{\gamma,j}(\tau_1,\tau_2)$ (continuous) and ordered products $U_{\gamma,j}(\tau_1,\tau_2)$, $W_{\gamma,j}(\tau_1,\tau_2)$. Each product has factors $e^{-i(\alpha\tau_1+\beta\tau_2)H_g}$ with $H_0=V$, $H_1=T$. All of these, and a constant $C$, depend only on $p$ and the formula. They satisfy, for every $\gamma\in\{0,1\}^{p+1}$ and $j$, $\int_0^td\tau_1\int_0^{\tau_1}d\tau_2|a_{\gamma,j}(\tau_1,\tau_2)|\le Ct^{p+1}$ for $t\ge0$ (Eq. (22)). Furthermore, let $T,V$ be Hermitian matrices of any finite size such that $S_p$ is a $p$th-order formula for $H=T+V$. Then for every $t\ge0$
--   $$S_p(t)-e^{-itH}=\int_0^td\tau_1\int_0^{\tau_1}d\tau_2\sum_{\gamma,j}a_{\gamma,j}(\tau_1,\tau_2)\,e^{-i(t-\tau_1)H}U_{\gamma,j}(\tau_1,\tau_2)[H_{\gamma_{p+1}},\cdots[H_{\gamma_2},H_{\gamma_1}]]W_{\gamma,j}(\tau_1,\tau_2)$$
--   (Eq. (21)).
--
--   Differences from the source:
--   - reading: "j goes through a constant range of numbers (depending on the order p)"; U, W "products of evolutions of T and V with time variables τ1 and τ2"; coefficients a_{γ,j} → J, a_{γ,j} and the exponent lists of U_{γ,j}, W_{γ,j} (factors e^{−i(ατ₁+βτ₂)H_g}) are chosen before T, V and depend only on p and the formula; reason: this is what the cited construction ([26, App. C], [27, Thms. 3–5]) gives, and what makes (22) and Theorem 1 uniform
--   - reading: ∫∫|a_{γ,j}| = O(t^{p+1}) → ∃ C (depending only on p and the formula) with ∫_0^t∫_0^{τ₁}|a_{γ,j}| ≤ C t^{p+1} for every t ≥ 0, each γ, j; reason: O(·) hides a constant depending only on p (footnote 10); the bound is used for all t in Theorem 1
--   - reading: coefficients a_{γ,j}(τ₁, τ₂) → continuous functions of (τ₁, τ₂); reason: the coefficients of the cited representation are polynomials; continuity makes the integrals of (21)–(22) genuine
--   - reading: "H = T + V a two-term Hamiltonian" → T, V Hermitian matrices over any finite index type; reason: a Hamiltonian is Hermitian; the paper works in finite dimension
--   - reading: "pth-order formula S_p(t)" → HasOrder p F T V: ‖S(t) − e^{−itH}‖ = O(t^{p+1}) as t → 0 (spectral norm) for the given H = T + V; reason: the local order used by the cited commutator-scaling theory [27]; a formula of order p for every H (S_1, Suzuki) satisfies it
--   - reading: t (an evolution time, unrestricted in (21)) → t ≥ 0 in (21) and (22); reason: t is the simulation time, as in (19)–(20) and Theorem 1, and (22) compares the integral with t^{p+1}
--   - encoding: S_p(t) any two-term product formula (e.g. (17)–(18)) → S(t) = ∏_{υ=1}^{Υ} e^{−it a_υ T}e^{−it b_υ V} (υ = 1 leftmost) with real a_υ, b_υ; reason: every product of exponentials of T and V has this form after inserting zero coefficients
--   - encoding: operator-valued double integral → entrywise interval integrals ∫_0^t ∫_0^{τ₁}; reason: Mathlib gives matrices no global norm; the entrywise integral is the Bochner integral in finite dimension
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 1 (p. 10)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_93.hex_99.Def_FermiTrotter_Formula

open scoped Matrix ComplexOrder

namespace FermiTrotter

/-- **Proposition 1** (commutator representation of Trotter error, p. 10). Let `p ≥ 1` and let
`S_p(t)` be a two-term product formula. There are a finite range `j ∈ {0, …, J−1}` (depending only
on `p` and the formula), coefficients `a_{γ,j}(τ₁, τ₂)` and products `U_{γ,j}(τ₁, τ₂)`,
`W_{γ,j}(τ₁, τ₂)` of evolutions of `T` and `V` with time variables `τ₁, τ₂` (each factor
`e^{−i(ατ₁+βτ₂)H_g}`, `H_0 = V`, `H_1 = T`), all determined by `p` and the formula, and a constant
`C`, such that for every two-term Hamiltonian `H = T + V` (`T`, `V` Hermitian) for which `S_p` is a
`p`th-order formula and every `t ≥ 0`,
`S_p(t) − e^{−itH} = ∫_0^t dτ₁ ∫_0^{τ₁} dτ₂ Σ_{γ,j} a_{γ,j}(τ₁,τ₂) e^{−i(t−τ₁)H} U_{γ,j}(τ₁,τ₂) [H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]] W_{γ,j}(τ₁,τ₂)`
(Eq. (21)), `γ ∈ {0,1}^{p+1}`, and `∫_0^t dτ₁ ∫_0^{τ₁} dτ₂ |a_{γ,j}(τ₁,τ₂)| ≤ C t^{p+1}`
(Eq. (22)). -/
theorem proposition_1 (p : ℕ) (hp : 1 ≤ p) (F : TwoTermFormula) :
    ∃ (J : ℕ) (a : (Fin (p + 1) → Fin 2) → Fin J → ℝ → ℝ → ℂ)
      (U W : (Fin (p + 1) → Fin 2) → Fin J → List (Fin 2 × ℝ × ℝ)) (C : ℝ),
      (∀ γ j, Continuous fun x : ℝ × ℝ => a γ j x.1 x.2) ∧
      (∀ γ j, ∀ t : ℝ, 0 ≤ t →
        ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..τ₁, ‖a γ j τ₁ τ₂‖ ≤ C * t ^ (p + 1)) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T V : Matrix ι ι ℂ),
        T.IsHermitian → V.IsHermitian → HasOrder p F T V → ∀ t : ℝ, 0 ≤ t →
          F.eval T V t - evol (T + V) t =
            iint t fun τ₁ τ₂ => ∑ γ, ∑ j, a γ j τ₁ τ₂ •
              (evol (T + V) (t - τ₁) * evolProd T V (U γ j) τ₁ τ₂ *
                nestedCommSeq (fun q => if γ q = 0 then V else T) *
                evolProd T V (W γ j) τ₁ τ₂) := by sorry

end FermiTrotter
