-- Prove2me | Theorems.hex_c2.hex_9c.Thm_DupuisDecoupling_SideInfo_theorem_4_1
-- name    : DupuisDecoupling.SideInfo.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:42.130714+00:00
-- url     : https://prove2.me/theorems/c29c7bfa-4657-5b2c-88ba-4e4139ba2f19
-- title:
--   Theorem 4.1 — rate-limited entanglement-assisted region with side information, and its EA corollary
-- statement:
--   Let $(\mathcal N^{A'S\to C},|\phi\rangle^{SS'})$ be a quantum channel with side information at the transmitter and $\sigma^{AA'S}$ any mixed state with $\sigma^S=\phi^S$ ($A$ of any finite dimension). Then:
--
--   1. every rate point $(Q,E)$, $E\ge0$, with $Q+E<H(A|S)_\sigma$ and $Q-E<I(A\rangle C)_{\mathcal N(\sigma)}$ is achievable for transmission with rate-limited entanglement assistance;
--   2. every rate $Q<\tfrac12[I(A;C)_{\mathcal N(\sigma)}-I(A;S)_\sigma]$ is achievable for entanglement-assisted transmission.
--
--   Achievability is that of §4.2 (p. 58).
--
--   Differences from the source:
--   - reading: the channel N^{A′S→C} is a "superoperator" (p. 57), called a "quantum channel" in the theorem → N is a CPTP linear map (hypothesis IsCPTP N); reason: the theorem calls (N, φ) a quantum channel, a trace-preserving superoperator (p. 8); the chapter evaluates entropies of N(σ) as states; the brief records CPTP as a standing assumption
--   - reading: |M_n| = |R_n| = 2^{nQ}, |Ã_n| = |B_n| = 2^{nE} (p. 58) → |M_n| = |R_n| = ⌈2^{nQ}⌉, |Ã_n| = |B_n| = ⌊2^{nE}⌋ (msgDim, entDim); reason: 2^{nQ}, 2^{nE} need not be integers; rounding the message dimension up and the entanglement dimension down never makes a code easier, and log of either over n tends to Q, E
--   - reading: "any rate point (Q, E)" → hypothesis 0 ≤ E in clause 1; reason: rate points have E ⩾ 0: |Ã_n| = 2^{nE} is a dimension, and p. 58 quantifies "there exists a E ⩾ 0"
--   - encoding: a sequence of codes of length n → a code for every n : ℕ (n = 0 included) with error tending to 0; reason: the limit ignores finitely many terms; the n = 0 code (one-dimensional message) is trivial
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 4.1, p. 58

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic
import Definitions.hex_8d.hex_5f.Def_DupuisDecoupling_SideInfo_Coding

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-- **Theorem 4.1**, Dupuis, arXiv:1004.1641v1, p. 58. Let `(N^{A′S→C}, |φ⟩^{SS′})` be a quantum
channel with side information at the transmitter and `σ^{AA′S}` any mixed state with
`σ^S = φ^S`. Then (i) every rate point `(Q, E)`, `E ⩾ 0`, with `Q + E < H(A|S)_σ` and
`Q − E < I(A⟩C)_{N(σ)}` is achievable with rate-limited entanglement assistance, and (ii) every
rate `Q < ½[I(A;C)_{N(σ)} − I(A;S)_σ]` is achievable for entanglement-assisted transmission. -/
theorem theorem_4_1 {A A' S S' C : Type} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C]
    [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (hN : IsCPTP N)
    (φ : S × S' → ℂ) (hφ : IsUnitVector φ)
    (σ : Matrix ((A × A') × S) ((A × A') × S) ℂ) (hσ : WildeQIT.IsDensityOperator σ)
    (hσS : margS σ = QFairEx.ptraceRight (DupuisDecoupling.Decoupling.proj φ)) :
    (∀ Q E : ℝ, 0 ≤ E → Q + E < condEntropy (margAS σ) →
        Q - E < DupuisDecoupling.Coding.coherentInfo (chanOut N σ) → IsAchievable N φ Q E) ∧
      (∀ Q : ℝ, Q < (1 / 2 : ℝ) * (mutualInfo (chanOut N σ) - mutualInfo (margAS σ)) →
        IsEAAchievable N φ Q) := by sorry

end DupuisDecoupling.SideInfo
