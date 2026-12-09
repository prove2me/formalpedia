-- Prove2me | Theorems.hex_cd.hex_53.Thm_DupuisDecoupling_SideInfo_theorem_4_5
-- name    : DupuisDecoupling.SideInfo.theorem_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:42.12974+00:00
-- url     : https://prove2.me/theorems/cd5329e2-339a-5d8e-aadf-0f113c4b3d1a
-- title:
--   Theorem 4.5 — entanglement-assisted quantum capacity of a channel with side information at the transmitter
-- statement:
--   The entanglement-assisted quantum capacity of a quantum channel with side information at the transmitter $(\mathcal N^{A'S\to C},|\phi\rangle^{SS'})$ is
--   $$C=\sup_\sigma\Big\{\tfrac12I(A;C)_\omega-\tfrac12I(A;S)_\sigma\Big\},$$
--   the supremum over all mixed states $\sigma^{AA'S}$ (with $A$ of any finite dimension) such that $\sigma^S=\phi^S$, and $\omega^{AC}=\mathcal N^{A'S\to C}(\sigma^{AA'S})$. Here $C$ is the supremum of the rates $Q$ achievable for entanglement-assisted transmission (§4.2, p. 58); the equality comprises the achievability and the converse.
--
--   Differences from the source:
--   - reading: the channel N^{A′S→C} is a "superoperator" (p. 57), called a "quantum channel" in the theorem → N is a CPTP linear map (hypothesis IsCPTP N); reason: the theorem calls (N, φ) a quantum channel, a trace-preserving superoperator (p. 8); the chapter evaluates entropies of N(σ) as states; the brief records CPTP as a standing assumption
--   - reading: |M_n| = |R_n| = 2^{nQ}, |Ã_n| = |B_n| = 2^{nE} (p. 58) → |M_n| = |R_n| = ⌈2^{nQ}⌉, |Ã_n| = |B_n| = ⌊2^{nE}⌋ (msgDim, entDim); reason: 2^{nQ}, 2^{nE} need not be integers; rounding the message dimension up and the entanglement dimension down never makes a code easier, and log of either over n tends to Q, E
--   - encoding: a sequence of codes of length n → a code for every n : ℕ (n = 0 included) with error tending to 0; reason: the limit ignores finitely many terms; the n = 0 code (one-dimensional message) is trivial
--   - encoding: C = sup of EA-achievable rates; sup over σ^{AA′S} → both sides EReal suprema (eaCapacity, sideInfoFormula), A = Fin d for d ∈ ℕ; reason: Lean convention; no junk value of a real sSup, every finite-dimensional A is isomorphic to some Fin d
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 4.5, p. 64

import Mathlib
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic
import Definitions.hex_8d.hex_5f.Def_DupuisDecoupling_SideInfo_Coding

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-- **Theorem 4.5**, Dupuis, arXiv:1004.1641v1, p. 64. The entanglement-assisted quantum
capacity of a quantum channel with side information at the transmitter `(N^{A′S→C}, |φ⟩^{SS′})`
is `C = sup_σ {½ I(A;C)_ω − ½ I(A;S)_σ}`, the supremum over all mixed states `σ^{AA′S}` (any
finite `|A|`) with `σ^S = φ^S` and `ω^{AC} = N^{A′S→C}(σ^{AA′S})`. Both sides are `EReal`
suprema; the equality is the achievability and the converse together. -/
theorem theorem_4_5 {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (hN : IsCPTP N)
    (φ : S × S' → ℂ) (hφ : IsUnitVector φ) :
    eaCapacity N φ = sideInfoFormula N φ := by sorry

end DupuisDecoupling.SideInfo
