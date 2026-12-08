-- Prove2me | Theorems.hex_70.hex_ce.Thm_QNonlinSingle_theorem_1
-- name    : QNonlinSingle.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:34.209157+00:00
-- url     : https://prove2.me/theorems/70cefcb6-b72b-5825-817b-1dc8a3dc6c7c
-- title:
--   Theorem 1 — CBNE estimates all tr(Oρ^k) and p_k up to order t from few settings
-- statement:
--   For every constant integer $t\ge1$ and failure probability $\delta\in(0,1)$ there are constants $c_1,c_2>0$ (depending only on $t$ and $\delta$) such that for every $d=2^n$, state $\rho$, Hermitian observable $O$ with $\|O\|\le1$, accuracy $0<\epsilon<1$ and unitary $2(t+1)$-design $\mathcal E$: with $O_0=O-\operatorname{tr}(O)\mathbb 1/d$, $\mathfrak B=\max\{\operatorname{tr}(O_0^2),1\}$ and $\Xi_1=\mathfrak B/(d\epsilon^2)$, the CBNE protocol (Algorithm 1) with $N_U=\lceil\max\{1,c_1\Xi_1\}\rceil$ settings and any $N_M\ge c_2\,d\min\{\Xi_1^{1/t},1\}$ shots per setting returns, with probability at least $1-\delta$, estimates with $|\hat o_k-\operatorname{tr}(O\rho^k)|\le\epsilon$ for all $k=1,\dots,t$ and $|\hat p_k-p_k|\le\epsilon$ for all $k=2,\dots,t$, simultaneously. (State moments: $O=\mathbb 1$.)
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - reading: 'with high probability', constants c_i > 0 independent of d, ϵ, 𝔅 (or O) → ∀ δ ∈ (0,1) ∃ constants depending only on t and δ, chosen before n, ρ, O, ϵ, the ensemble and N_U, N_M; the joint event that every listed estimate is ϵ-accurate has probability ≥ 1 − δ; reason: each proof starts 'Let 0 < δ < 1 be a constant' and bounds the joint failure by a union bound (SM pp. 6, 14, 25)
--   - encoding: N_U = max{1, c₁Ξ₁} (a real number) → N_U = ⌈max{1, c₁Ξ₁}⌉₊ (Nat.ceil); reason: the number of settings is an integer; the ceiling is the smallest admissible integer
--   - encoding: ℰ forms a unitary 2(t+1)-design: Φ_ℰ = Φ_H for the 2(t+1)-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2(t+1)) (published: equal moment operators E[U^{⊗2(t+1)} ⊗ Ū^{⊗2(t+1)}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U_s i.i.d. from ℰ; given U_s, N_M outcomes i.i.d. with Born probabilities ⟨b|U_sρU_s†|b⟩ → cbneLaw ν ρ N_U N_M: Σ over outcome arrays of (Π_s ν)-densities Π_{s,i} Pr_ρ(b_{s,i}|U_s); the probability of the success set; reason: the measure is exactly the law of (U_s, b_{s,i}) described in Algorithm 1 and SM p. 3
-- source:
--   arXiv:2605.09958v2, Theorem 1, p. 3

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Theorem 1, p. 3 (formal version Theorem S2, SM p. 14): for every constant
integer `t ≥ 1` and failure probability `δ ∈ (0,1)` there are constants `c₁, c₂ > 0` (depending
only on `t`, `δ`) such that for every `d = 2^n`, state `ρ`, Hermitian `O` with `‖O‖ ≤ 1`,
`ϵ ∈ (0,1)` and unitary `2(t+1)`-design, the CBNE protocol (Algorithm 1) with
`N_U = ⌈max{1, c₁Ξ₁}⌉`, `N_M ≥ c₂ d min{Ξ₁^{1/t}, 1}`, `Ξ₁ = 𝔅/(dϵ²)`, `𝔅 = max{tr(O₀²), 1}`,
returns with probability at least `1 − δ` estimates with `|ô_k − tr(Oρ^k)| ≤ ϵ` for all
`k = 1, …, t` and `|p̂_k − p_k| ≤ ϵ` for all `k = 2, …, t`. -/
theorem theorem_1 (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ε : ℝ) (μH ν : Measure (U (2 ^ n))) [IsProbabilityMeasure ν]
        (NU NM : ℕ),
        IsDensity ρ → O.IsHermitian → opNorm O ≤ 1 → 0 < ε → ε < 1 →
        IsHaarProb μH → IsExactDesign μH ν (2 * (t + 1)) →
        let Ξ₁ : ℝ := frakB O / ((2 ^ n : ℝ) * ε ^ 2)
        NU = ⌈max 1 (c₁ * Ξ₁)⌉₊ →
        c₂ * (2 ^ n : ℝ) * min (Ξ₁ ^ (1 / (t : ℝ))) 1 ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
          cbneLaw ν ρ NU NM {ω | (∀ k ∈ Finset.Icc 1 t, |oHat O ω k - obsMoment O ρ k| ≤ ε) ∧
            (∀ k ∈ Finset.Icc 2 t, |pHat ω k - moment ρ k| ≤ ε)} := by sorry

end QNonlinSingle
