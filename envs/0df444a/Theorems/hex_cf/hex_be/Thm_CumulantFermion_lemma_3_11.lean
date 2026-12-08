-- Prove2me | Theorems.hex_cf.hex_be.Thm_CumulantFermion_lemma_3_11
-- name    : CumulantFermion.lemma_3_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:52.753268+00:00
-- url     : https://prove2.me/theorems/cfbef7b5-ef39-5dbe-a57a-accc8d05293c
-- title:
--   Lemma 3.11 — truncation at $S\ge c(1+\log(1/\epsilon))$, absolute $c$: $|\mathrm{Tr}(Oe^{-\beta H})/Z-\sum_{s\le S}\Xi^O_s|\le\epsilon$
-- statement:
--   There are absolute constants $C,c>0$ such that for every $M$, every finite mode set $\Omega$, Hermitian $h$, $\beta>0$, finite family of terms with $1\le m_P\le M$ and Hermitian $V$, $L_g$-summable $g$ and $L_V$-summable $V$ with $\beta4^MML_VL_g<C$, every observable $O=\Psi_{P^*}$ with $m_{P^*}\le M$, every $\epsilon\in(0,1)$ and every $S\ge c(1+\log(1/\epsilon))$: $\big|\frac1Z\mathrm{Tr}(Oe^{-\beta H})-\sum_{s=1}^S\Xi^O_s\big|\le\epsilon$, where $\Xi^O_s=\frac{(-1)^{s-1}}{\beta(s-1)!}\sum_{P_1=P^*,P_2..P_s\in\mathcal P}v_{P_2}\cdots v_{P_s}\int_{[0,\beta]^s}E_c(\{P_i,\tau_i\})\,d\tau$.
--
--   Differences from the source:
--   - reading: S = Ω(log(1/ϵ)) and error O(ϵ), universal constants (p. 15) → S ≥ c (1 + log(1/ϵ)) with c absolute (independent of M and of the model), error ≤ ϵ; reason: a universal factor in front of ϵ is absorbed by enlarging the universal c; the summand 1 keeps the threshold away from 0 as ϵ → 1, where S = 0 terms would leave the whole sum as error
--   - reading: Ξ^O_s of Eq. (35) (tree form with the printed α_{T,χ}, G_0 diagonal) → Ξ^O_s in the cumulant form of the display on p. 30 (second line); reason: the printed tree form makes the lemma false at V = 0 (Ξ^O_1 = g_0(a,b) ≠ ⟨ψ_b†ψ_a⟩ = ((1+e^{βh})^{−1})_{ab}); p. 30 defines Ξ^O_s from E_c and (35) is meant to equal it
--   - reading: the Hamiltonian H (coefficients v_P unrestricted) → V Hermitian (so H = H₀ + V is Hermitian), β > 0; reason: Tr(Oe^{−βH})/Z is a thermal expectation; Ξ^O_s carries the factor 1/β
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: M = max_P m_P (Definition 1), the maximal interaction size → M is any upper bound: hypotheses ∀ p, 1 ≤ m_{P_p} and m_{P_p} ≤ M; reason: the bound is stated for every upper bound of the sizes, in particular for the maximum; the standing 1 ≤ m_P is kept
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: time ordering T at equal times (unspecified) → stable sort: equal times keep increasing index order; reason: the equal-time set is a null set in every τ-integral, so integrals do not depend on the rule
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.11, p. 31

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 3.11.** There are absolute constants `C, c > 0` such that for every `M` and every model
(Hermitian `h`, `β > 0`, terms with `1 ≤ m_P ≤ M`, Hermitian `V`), `L_g`-summable `g` and `L_V`-summable `V`
with `β 4^M M L_V L_g < C`, every observable `O = Ψ_{P*}` with `m_{P*} ≤ M`, every `ϵ ∈ (0,1)` and every
`S ≥ c (1 + log(1/ϵ))`: `|Tr(O e^{−βH})/Z − Σ_{s=1}^S Ξ^O_s| ≤ ϵ`, with `Ξ^O_s` in the cumulant form of p. 30.
The printed `S = Ω(log(1/ϵ))` and `O(ϵ)` carry universal constants (p. 15), so `c` does not depend on `M`
(arXiv:2512.12010v2, Lemma 3.11, p. 31). -/
theorem lemma_3_11 :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ,
      ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ), h.IsHermitian →
      ∀ (β : ℝ), 0 < β →
      ∀ {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ),
        (∀ p, 1 ≤ (P p).m) → (∀ p, (P p).m ≤ M) → (Vop P v).IsHermitian →
      ∀ (Lg LV : ℝ), IsLgSummable β h Lg → IsLVSummable P v LV →
        β * 4 ^ M * M * LV * Lg < C →
      ∀ Ps : Term Ω, Ps.m ≤ M →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 → ∀ S : ℕ, c * (1 + Real.log (1 / ϵ)) ≤ S →
        ‖(Psi Ps * NormedSpace.exp (-(β : ℂ) • (H0op h + Vop P v))).trace /
              partFn β (H0op h + Vop P v) -
            ∑ n ∈ Finset.range S, XiO β h P v Ps n‖ ≤ ϵ := by sorry

end CumulantFermion
