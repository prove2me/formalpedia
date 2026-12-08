-- Prove2me | Theorems.hex_a7.hex_d2.Thm_QNonlinSingle_theorem_4
-- name    : QNonlinSingle.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:12.341217+00:00
-- url     : https://prove2.me/theorems/a7d2eaa3-301e-552e-bd5b-776683c74615
-- title:
--   Theorem 4 — PTME estimates p^PT_2, …, p^PT_t from few settings (corrected: coefficients of Eq. (17))
-- statement:
--   For every constant integer $t\ge2$ and failure probability $\delta\in(0,1)$ there are $c_1,c_2,c_3>0$ (depending only on $t,\delta$) such that for all qubit subsystems $A=A_1A_2$, $B$ with $d_{A_2}=d_B$ (so $d_A\ge d_B$), every state $\rho_{AB}$, every $0<\epsilon<1$ with $d_A\epsilon\ge c_1$ and every unitary $2t$-design on $\mathcal H_A$: with $\Xi_2=d_B/(d_A\epsilon^2)$, the PTME protocol (Algorithm 2) with $N_U=\lceil\max\{1,c_2\Xi_2\}\rceil$ and any $N_M\ge c_3d_Ad_B\min\{\Xi_2^{1/t},1\}$ returns, with probability at least $1-\delta$, estimates with $|\hat p^{PT}_k-p^{PT}_k|\le\epsilon$ for all $k=2,\dots,t$, where $p^{PT}_k=\operatorname{tr}[(\rho_{AB}^{\top_B})^k]$.
--
--   Differences from the source:
--
--   - encoding: qubit subsystems A, B with d_A ≥ d_B, A = A₁A₂, d_A = d_{A₁}d_{A₂}, d_{A₂} = d_B → n_{A₁}, n_B : ℕ with d_{A₁} = 2^{n_{A₁}}, d_B = 2^{n_B}, d_A = d_{A₁}d_B; basis Fin d_A × Fin d_B, an A index split into (A₁, A₂) parts by finProdFinEquiv; reason: every qubit bipartition with n_A ≥ n_B is n_{A₁} = n_A − n_B; same instances
--   - encoding: r̂ ∈ {+1, −1} → r̂ : Bool with sgn true = 1, sgn false = −1; reason: relabelling
--   - reading: 'with high probability', constants c_i > 0 independent of d, ϵ, 𝔅 (or O) → ∀ δ ∈ (0,1) ∃ constants depending only on t and δ, chosen before n, ρ, O, ϵ, the ensemble and N_U, N_M; the joint event that every listed estimate is ϵ-accurate has probability ≥ 1 − δ; reason: each proof starts 'Let 0 < δ < 1 be a constant' and bounds the joint failure by a union bound (SM pp. 6, 14, 25)
--   - encoding: N_U = max{1, c₂Ξ₂} (a real number) → N_U = ⌈max{1, c₂Ξ₂}⌉₊ (Nat.ceil); reason: the number of settings is an integer; the ceiling is the smallest admissible integer
--   - encoding: ℰ forms a unitary 2t-design: Φ_ℰ = Φ_H for the 2t-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2t) (published: equal moment operators E[U^{⊗2t} ⊗ Ū^{⊗2t}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U on H_A; per shot b̂ ∈ [d_{A₁}] (computational basis of A₁) and r̂ = ±1 from G_± = (I ± S)/2 on A₂ ∪ B; Born probabilities (S108) → ptmeSetting / ptmeLaw: the setting and data laws with outcome probabilities tr[ρ_U(|b⟩⟨b|_{A₁} ⊗ G_r)]; reason: the law of Algorithm 2's data
--   - correction: Eq. (17): ζ^PT_3 = 1/6 + p^PT_2/3 + p^PT_3/2, Step 11 solves (17) → the inversion map (invZeta) of the cycle-type expansion ζ^PT_3 = 1/6 + p^PT_2/2 + p^PT_3/3, and in general ζ^PT_k = (1/k!) Σ_π Π_cycles p^PT_{|c|}; reason: (S113) gives ζ^PT_k = (1/k!) Σ_π tr[(ρ^{⊤_B})^{⊗k} R_π]: the 3 transpositions of S_3 contribute p^PT_2 and the 2 three-cycles p^PT_3, so the printed coefficients 1/3, 1/2 are swapped (cf. ζ_3 in (3)); with the printed ones Step 11 would be biased
-- source:
--   arXiv:2605.09958v2, Theorem 4, p. 4

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_06.hex_58.Def_QNonlinSingle_PTME
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Theorem 4, p. 4 (restated as Theorem S4, SM p. 25): for every constant
integer `t ≥ 2` and `δ ∈ (0,1)` there are `c₁, c₂, c₃ > 0` (depending only on `t`, `δ`) such that
for all qubit subsystems `A = A₁A₂`, `B` with `d_{A₂} = d_B` (so `d_A ≥ d_B`), every state `ρ_{AB}`,
every `ϵ ∈ (0,1)` with `d_Aϵ ≥ c₁` and every unitary `2t`-design on `H_A`, the PTME protocol
(Algorithm 2) with `N_U = ⌈max{1, c₂Ξ₂}⌉`, `N_M ≥ c₃ d_A d_B min{Ξ₂^{1/t}, 1}`,
`Ξ₂ = d_B/(d_Aϵ²)`, returns with probability at least `1 − δ` estimates with
`|p̂^{PT}_k − p^{PT}_k| ≤ ϵ` for all `k = 2, …, t`. -/
theorem theorem_4 (t : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (nA1 nB : ℕ) (ρ : OpAB nA1 nB) (ε : ℝ) (μH ν : Measure (U (dimA nA1 nB)))
        [IsProbabilityMeasure ν] (NU NM : ℕ),
        IsDensity ρ → 0 < ε → ε < 1 → c₁ ≤ (dimA nA1 nB : ℝ) * ε →
        IsHaarProb μH → IsExactDesign μH ν (2 * t) →
        let Ξ₂ : ℝ := (2 ^ nB : ℝ) / ((dimA nA1 nB : ℝ) * ε ^ 2)
        NU = ⌈max 1 (c₂ * Ξ₂)⌉₊ →
        c₃ * (dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1 ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
          ptmeLaw ν ρ NU NM {ω | ∀ k ∈ Finset.Icc 2 t, |pPTHat ω k - ptMoment ρ k| ≤ ε} := by sorry

end QNonlinSingle
