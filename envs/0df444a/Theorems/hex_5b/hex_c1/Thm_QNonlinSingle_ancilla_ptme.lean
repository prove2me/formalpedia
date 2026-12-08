-- Prove2me | Theorems.hex_5b.hex_c1.Thm_QNonlinSingle_ancilla_ptme
-- name    : QNonlinSingle.ancilla_ptme
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:10.778568+00:00
-- url     : https://prove2.me/theorems/5bc196d7-2c01-52ae-bc38-2c9a9cb4f59f
-- title:
--   PT moments with ancillas — one setting and no larger sample cost (corrected: coefficients of Eq. (17))
-- statement:
--   For every constant integer $t\ge2$ and $\delta\in(0,1)$ there are $K,c_3,C,C'>0$ (depending only on $t,\delta$) such that for all subsystems $A=A_1A_2$, $B$ as in Algorithm 2, every state $\rho_{AB}$, every pure ancilla state $\rho_a=|\varphi\rangle\langle\varphi|$ and every $0<\epsilon<1$: with $\Xi_2=d_B/(d_A\epsilon^2)$, add $n_a=\lceil\log_2(K\Xi_2)\rceil_+$ ancilla qubits in $\rho_a$ to subsystem $A$ (to its part $A_1$), so $d_{\tilde A}=2^{n_a}d_A$ and $\tilde\Xi_2=d_B/(d_{\tilde A}\epsilon^2)$, and run PTME on $\tilde\rho=\rho_{AB}\otimes\rho_a$ with a unitary $2t$-design on $\mathcal H_{\tilde A}$, $N_U=1$ and any $N_M\ge c_3d_{\tilde A}d_B\min\{\tilde\Xi_2^{1/t},1\}$. Then, with probability at least $1-\delta$, $|\hat p^{PT}_k-p^{PT}_k(\rho_{AB})|\le\epsilon$ for all $k=2..t$; the targets are preserved, $\operatorname{tr}[(\tilde\rho^{\top_B})^k]=\operatorname{tr}[(\rho_{AB}^{\top_B})^k]$ for $k\ge1$; $n_a\le2\log_2(1/\epsilon)+C$; and the smallest admissible $N_M$ is at most $C'$ times Theorem 4's sample cost $\max\{1,\Xi_2\}\cdot d_Ad_B\min\{\Xi_2^{1/t},1\}$.
--
--   Differences from the source:
--
--   - encoding: qubit subsystems A, B with d_A ≥ d_B, A = A₁A₂, d_A = d_{A₁}d_{A₂}, d_{A₂} = d_B → n_{A₁}, n_B : ℕ with d_{A₁} = 2^{n_{A₁}}, d_B = 2^{n_B}, d_A = d_{A₁}d_B; basis Fin d_A × Fin d_B, an A index split into (A₁, A₂) parts by finProdFinEquiv; reason: every qubit bipartition with n_A ≥ n_B is n_{A₁} = n_A − n_B; same instances
--   - encoding: r̂ ∈ {+1, −1} → r̂ : Bool with sgn true = 1, sgn false = −1; reason: relabelling
--   - reading: 'with high probability', constants c_i > 0 independent of d, ϵ, 𝔅 (or O) → ∀ δ ∈ (0,1) ∃ constants depending only on t and δ, chosen before n, ρ, O, ϵ, the ensemble and N_U, N_M; the joint event that every listed estimate is ϵ-accurate has probability ≥ 1 − δ; reason: each proof starts 'Let 0 < δ < 1 be a constant' and bounds the joint failure by a union bound (SM pp. 6, 14, 25)
--   - encoding: ℰ forms a unitary 2t-design: Φ_ℰ = Φ_H for the 2t-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2t) (published: equal moment operators E[U^{⊗2t} ⊗ Ū^{⊗2t}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U on H_A; per shot b̂ ∈ [d_{A₁}] (computational basis of A₁) and r̂ = ±1 from G_± = (I ± S)/2 on A₂ ∪ B; Born probabilities (S108) → ptmeSetting / ptmeLaw: the setting and data laws with outcome probabilities tr[ρ_U(|b⟩⟨b|_{A₁} ⊗ G_r)]; reason: the law of Algorithm 2's data
--   - reading: 'at most 2log₂(ϵ⁻¹) + O(1) ancillary qubits (initialized in a pure state ρ_a) to subsystem A' → n_a = ⌈log₂(KΞ₂)⌉₊ (0 when KΞ₂ ≤ 1) with n_a ≤ 2log₂(1/ϵ) + C, any pure ρ_a = |φ⟩⟨φ|, joined to the A₁ part of A; reason: the count that makes Theorem 4 give N_U = 1 in the enlarged system (d_Ãϵ² ≥ K d_B); joining A₁ keeps d_{A₂} = d_B as Algorithm 2 requires
--   - reading: 'does not increase the sample cost' → the smallest admissible N_M (with N_U = 1) is at most C'·max{1, Ξ₂}·d_A d_B min{Ξ₂^{1/t}, 1}, Theorem 4's N_U N_M up to constants; reason: sample costs are stated up to constants throughout
--   - correction: Eq. (17): ζ^PT_3 = 1/6 + p^PT_2/3 + p^PT_3/2, Step 11 solves (17) → the inversion map (invZeta) of the cycle-type expansion ζ^PT_3 = 1/6 + p^PT_2/2 + p^PT_3/3, and in general ζ^PT_k = (1/k!) Σ_π Π_cycles p^PT_{|c|}; reason: (S113) gives ζ^PT_k = (1/k!) Σ_π tr[(ρ^{⊤_B})^{⊗k} R_π]: the 3 transpositions of S_3 contribute p^PT_2 and the 2 three-cycles p^PT_3, so the printed coefficients 1/3, 1/2 are swapped (cf. ζ_3 in (3)); with the printed ones Step 11 would be biased
-- source:
--   arXiv:2605.09958v2, main text, ancilla-assisted PTME, pp. 4–5 (PDF 4–5)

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

/-- arXiv:2605.09958v2, main text pp. 4–5 (PDF 4–5): single-setting PTME with ancillas. For
every `t ≥ 2` and `δ ∈ (0,1)` there are constants `K, c₃, C, C' > 0` such that adding
`n_a = ⌈log₂(KΞ₂)⌉₊ ≤ 2 log₂(1/ϵ) + C` ancilla qubits in a pure state `ρ_a = |φ⟩⟨φ|` to subsystem
`A` (to its part `A₁`) and running PTME on `ρ̃ = ρ_{AB} ⊗ ρ_a` with a unitary `2t`-design on
`H_Ã`, `N_U = 1` and `N_M ≥ c₃ d_Ã d_B min{Ξ̃₂^{1/t}, 1}` (`Ξ̃₂ = d_B/(d_Ãϵ²)`) returns with
probability at least `1 − δ` all `p^{PT}_k` (`k = 2, …, t`) within `ϵ`; the target values are
preserved, `tr[(ρ̃^{⊤_B})^k] = tr[(ρ_{AB}^{⊤_B})^k]`; and the smallest admissible `N_M` is at
most `C'` times Theorem 4's sample cost `max{1, Ξ₂} · d_A d_B min{Ξ₂^{1/t}, 1}`. -/
theorem ancilla_ptme (t : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ K c₃ C C' : ℝ, 0 < K ∧ 0 < c₃ ∧ 0 < C ∧ 0 < C' ∧
      ∀ (nA1 nB na : ℕ) (ρ : OpAB nA1 nB) (φ : Fin (2 ^ na) → ℂ) (ε : ℝ)
        (μH ν : Measure (U (dimA (nA1 + na) nB))) [IsProbabilityMeasure ν] (NM : ℕ),
        IsDensity ρ → star φ ⬝ᵥ φ = 1 → 0 < ε → ε < 1 →
        let Ξ₂ : ℝ := (2 ^ nB : ℝ) / ((dimA nA1 nB : ℝ) * ε ^ 2)
        na = ⌈Real.logb 2 (K * Ξ₂)⌉₊ →
        IsHaarProb μH → IsExactDesign μH ν (2 * t) →
        let Ξt : ℝ := (2 ^ nB : ℝ) / ((dimA (nA1 + na) nB : ℝ) * ε ^ 2)
        c₃ * (dimA (nA1 + na) nB : ℝ) * (2 ^ nB : ℝ) * min (Ξt ^ (1 / (t : ℝ))) 1 ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
            ptmeLaw ν (ptAncExtend ρ (vecMulVec φ (star φ))) 1 NM
              {ω | ∀ k ∈ Finset.Icc 2 t, |pPTHat ω k - ptMoment ρ k| ≤ ε} ∧
          (∀ k : ℕ, 1 ≤ k → ptMoment (ptAncExtend ρ (vecMulVec φ (star φ))) k = ptMoment ρ k) ∧
          (na : ℝ) ≤ 2 * Real.logb 2 (1 / ε) + C ∧
          (⌈c₃ * (dimA (nA1 + na) nB : ℝ) * (2 ^ nB : ℝ) * min (Ξt ^ (1 / (t : ℝ))) 1⌉₊ : ℝ) ≤
            C' * (max 1 Ξ₂ * ((dimA nA1 nB : ℝ) * (2 ^ nB : ℝ) * min (Ξ₂ ^ (1 / (t : ℝ))) 1)) := by sorry

end QNonlinSingle
