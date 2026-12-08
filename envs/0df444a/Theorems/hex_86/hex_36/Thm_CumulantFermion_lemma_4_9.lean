-- Prove2me | Theorems.hex_86.hex_36.Thm_CumulantFermion_lemma_4_9
-- name    : CumulantFermion.lemma_4_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:44.129505+00:00
-- url     : https://prove2.me/theorems/8636af2b-e8c9-5c58-aaf1-24e770b6369a
-- title:
--   Lemma 4.9 (corrected: log-series identity when the series converges) — Taylor coefficients of $\log(Z/Z_0)$, the cumulant series and (73) $E=\sum_\Pi\prod_B E_c$
-- statement:
--   For a finite mode set $\Omega$, Hermitian $h$, $\beta\ge0$ and a finite family of terms ($m_P\ge1$) with complex coefficients: (a) for every $s\ge1$, $\frac{(-1)^s}{s!}\sum_{P_1..P_s}v_{P_1}\cdots v_{P_s}\int_{[0,\beta]^s}E_c\,d\tau=\frac1{s!}\frac{d^s}{d\lambda^s}\log\frac{\mathrm{Tr}\,e^{-\beta(H_0+\lambda V)}}{Z_0}\Big|_{\lambda=0}$ (complex $\lambda$); (b) if $V$ is Hermitian and the series converges (its partial sums have a limit), then $\log(Z/Z_0)=\sum_{s\ge1}\frac{(-1)^s}{s!}\sum v_{P_1}\cdots v_{P_s}\int_{[0,\beta]^s}E_c\,d\tau$; (c) (73): for every $s\ge1$, $P_1..P_s\in\mathcal P$ and $\tau\in[0,\beta]^s$, $E(\{P_i,\tau_i\}_{i\in[s]})=\sum_{\Pi\in\mathcal P_s}\prod_{B\in\Pi}E_c(\{P_i,\tau_i\}_{i\in B})$.
--
--   Differences from the source:
--   - correction: log(Z/Z₀) = Σ_{s≥1} ((−1)^s/s!) Σ v⋯v ∫ E_c, unconditionally → (a) each term is the s-th Taylor coefficient of λ ↦ log(Tr e^{−β(H₀+λV)}/Z₀) at 0; (b) the identity whenever V is Hermitian and the series converges; (c) (73) unchanged; reason: false unconditionally: one mode, h = 0, V = vψ†ψ (M = 1): log(Z/Z₀) = log((1+e^{−βv})/2), whose Taylor series in v has radius π/β (zeros of 1+e^{−βv} at ±iπ/β); for β = 1, v = 4 the series diverges. The proof is a formal Taylor expansion and p. 3 calls the expansion "the Taylor series of log Z in the interaction coefficients"; (b) is the form Theorem 3.1(ii) uses
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: time ordering T at equal times (unspecified) → stable sort: equal times keep increasing index order; reason: the equal-time set is a null set in every τ-integral, so integrals do not depend on the rule
--   - encoding: log(Z/Z₀) → Complex.log of the complex ratio partFn/partFn; reason: for Hermitian H the ratio is a positive real, where Complex.log is the real logarithm
--   - encoding: d/dλ at λ = 0 → iteratedDeriv s over complex λ of Complex.log(Tr e^{−β(H₀+λV)}/Z₀) at 0; reason: the function is analytic near λ = 0 (the ratio is 1 there); real and complex Taylor coefficients agree
--   - encoding: sum over s ≥ 1 → limit (Filter.Tendsto) of the partial sums Σ_{s=1}^S as S → ∞; reason: the printed series is the limit of its partial sums
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.9, p. 48

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.9** (Dyson expansion for the log-partition function), corrected. (a) For every `s ≥ 1` the
`s`-th term `((−1)^s/s!) Σ v_{P_1}⋯v_{P_s} ∫ E_c` of (14) is the `s`-th Taylor coefficient
`(1/s!) d^s/dλ^s log(Tr e^{−β(H₀+λV)} / Z₀)` at `λ = 0`. (b) If `V` is Hermitian and
the series `Σ_{s≥1} ((−1)^s/s!) Σ v⋯v ∫ E_c` converges (its partial sums have a limit), then its sum is
`log(Z/Z₀)`.
(c) Eq. (73): `E({P_i, τ_i}_{i∈[s]}) = Σ_{Π ∈ 𝒫_s} Π_{B∈Π} E_c({P_i, τ_i}_{i∈B})`. The printed identity
`log(Z/Z₀) = Σ_s …` without a convergence hypothesis is false (radius of convergence `π/β` for one mode)
(arXiv:2512.12010v2, Lemma 4.9, p. 48). -/
theorem lemma_4_9 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) {ι : Type} [Fintype ι] (P : ι → Term Ω) (hm : ∀ p, 1 ≤ (P p).m)
    (v : ι → ℂ) :
    (∀ s : ℕ, 1 ≤ s →
      cumulantTerm β h P v s =
        (1 / (s.factorial : ℂ)) *
          iteratedDeriv s
            (fun lam : ℂ => Complex.log (partFn β (H0op h + lam • Vop P v) / partFn β (H0op h))) 0) ∧
    ((Vop P v).IsHermitian →
      (∃ L : ℂ, Filter.Tendsto (fun S : ℕ => ∑ s ∈ Finset.Icc 1 S, cumulantTerm β h P v s)
        Filter.atTop (nhds L)) →
      Filter.Tendsto (fun S : ℕ => ∑ s ∈ Finset.Icc 1 S, cumulantTerm β h P v s) Filter.atTop
        (nhds (Complex.log (partFn β (H0op h + Vop P v) / partFn β (H0op h))))) ∧
    (∀ (s : ℕ), 1 ≤ s → ∀ (p : Fin s → ι) (τ : Fin s → ℝ), (∀ i, τ i ∈ Set.Icc 0 β) →
      Emom β h (P ∘ p) τ Finset.univ =
        ∑ part : Finpartition (Finset.univ : Finset (Fin s)),
          ∏ B ∈ part.parts, Ecum β h (P ∘ p) τ B) := by sorry

end CumulantFermion
