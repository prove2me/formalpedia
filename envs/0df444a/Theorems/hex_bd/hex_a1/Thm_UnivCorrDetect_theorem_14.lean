-- Prove2me | Theorems.hex_bd.hex_a1.Thm_UnivCorrDetect_theorem_14
-- name    : UnivCorrDetect.theorem_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:10.35748+00:00
-- url     : https://prove2.me/theorems/bda12459-ea2a-5207-82fd-3025482883cd
-- title:
--   Theorem 14 — universal one-way secret key distillation from the output of an unknown wiretap channel (corrected: $|x\rangle\langle x|_X$ restored in $\rho_{XBE}$)
-- statement:
--   Let $\mathcal X$, $\mathcal U$, $\mathcal T$ be finite alphabets and $B$, $E$ finite-dimensional systems. Fix a distribution $p$ on $\mathcal X$, a Markov chain $X\to U\to T$ given by conditional distributions $Q(u|x)$, $R(t|u)$, and real rates $R_1,R_2$. For every $\delta>0$ there is a single sequence of one-way secret key distillation protocols on $n$ copies with $K_n=\lceil2^{n(R_1-R_2-\delta)}\rceil$ key values. It is chosen from $p,Q,R,R_1,R_2,\delta$ without knowledge of $x\mapsto\rho^x_{BE}$. Take any tripartite state $\rho_{XBE}=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x_{BE}$ with
--   $$R_1<I(U:B|E')_{\rho'},\qquad R_2>I(U:E|E')_{\rho'},\qquad \rho'=\sum_{t,u,x}R(t|u)Q(u|x)p(x)|u\rangle\langle u|_U\otimes\rho^x_{BE}\otimes|t\rangle\langle t|_{B'}\otimes|t\rangle\langle t|_{E'}\ \ (87).$$
--   Then for every $\varepsilon>0$ and all large $n$ the protocol is a $(K_n,\varepsilon)$-protocol for $\rho_{XBE}^{\otimes n}$: $\|\rho_{K_AK_BE^nL}-\Phi^{K_n}\otimes\rho_{E^nL}\|_1\le\varepsilon$ (Eq. (85)).
--
--   Differences from the source:
--   - correction: ρ_XBE := Σ_x p(x) ⊗ ρ^x_BE (Theorem 14) → Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_BE; reason: typo: Eq. (84) defines the cqq state with |x⟩⟨x|_X
--   - reading: protocols 'depending only on p' → may depend on p, the chain (Q, R), the rates, δ and n, not on x ↦ ρ^x_BE; reason: the Markov chain is the parties' own preprocessing in (87); the remark after the theorem says the construction fixes the chain and does not know the state
--   - reading: achieve the key rate R1 − R2 (Definition 13) → for every δ > 0 one protocol sequence with ⌈2^{n(R1−R2−δ)}⌉ keys whose error (85) is eventually ≤ ε for every ε > 0; reason: Definition 13: for any ε, δ > 0 and large n a (2^{n(R−δ)}, ε) protocol; universality fixes the sequence before the state
--   - generalization: key rate R1 − R2 > 0 (Definition 13) → any reals R1, R2; reason: when R1 − R2 − δ ≤ 0, K_n = 1 and the error is 0; otherwise it is the printed theorem
--   - encoding: encoder E_{X→K_AL}, decoder D_{LB→K_B} (quantum maps) → stochastic encoder x^n ↦ (k_A, l) and, for each l, a POVM with outcomes k_B; reason: L is classical (announced to Bob and Eve); dephasing K_A, K_B fixes Φ^K ⊗ ρ_{E^nL} and does not increase the trace norm, so existence is unchanged
--   - encoding: I(U:B|E')_{ρ'} (not defined in the paper) → S(UE') + S(BE') − S(UBE') − S(E') on the marginal ρ'_{UBE'} (similarly for E); reason: standard conditional mutual information, base 2
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Theorem 14, p. 15

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_69.hex_8b.Def_UnivCorrDetect_Correlations
import Definitions.hex_76.hex_58.Def_UnivCorrDetect_SKDProtocol

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Theorem 14, p. 15. Universal one-way secret key distillation from the
output of an unknown wiretap channel: fix finite `X`, `U`, `T`, `B`, `E`, a distribution `p` on
`X`, a Markov chain `X → U → T` given by conditional distributions `Q(u|x)`, `R(t|u)`, and rates
`R₁`, `R₂`. For every `δ > 0` there is one sequence of one-way secret key distillation protocols
with `⌈2^{n(R₁−R₂−δ)}⌉` key values, chosen from `p`, `Q`, `R`, `R₁`, `R₂`, `δ` without knowledge of
the quantum part `x ↦ ρ^x_{BE}` of the state, such that for every
`ρ_{XBE} = Σ_x p(x)|x⟩⟨x| ⊗ ρ^x_{BE}` with `R₁ < I(U:B|E')_{ρ'}` and `R₂ > I(U:E|E')_{ρ'}`
(`ρ'` of Eq. (87)) and every `ε > 0`, the protocol on `ρ_{XBE}^{⊗n}` is a
`(⌈2^{n(R₁−R₂−δ)}⌉, ε)`-protocol (Eq. (85)) for all large `n`. -/
theorem theorem_14 (X U T B E : Type) [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (p : X → ℝ) (hp : IsProbVec p) (Q : X → U → ℝ) (hQ : ∀ x, IsProbVec (Q x))
    (Rc : U → T → ℝ) (hRc : ∀ u, IsProbVec (Rc u)) (R₁ R₂ : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ prot : (n : ℕ) → SKDProtocol X B n (msgCount (R₁ - R₂ - δ) n),
      ∀ ρs : X → Matrix (B × E) (B × E) ℂ, (∀ x, QAlgorithms.IsDensityMatrix (ρs x)) →
        R₁ < condMutualInfo (markovState p Q Rc fun x => QAlgorithms.traceRight (ρs x)) →
        condMutualInfo (markovState p Q Rc fun x => QAlgorithms.traceLeft (ρs x)) < R₂ →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, (prot n).error p ρs ≤ ε := by sorry

end UnivCorrDetect
