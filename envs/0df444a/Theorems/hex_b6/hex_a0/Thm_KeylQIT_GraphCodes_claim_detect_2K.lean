-- Prove2me | Theorems.hex_b6.hex_a0.Thm_KeylQIT_GraphCodes_claim_detect_2K
-- name    : KeylQIT.GraphCodes.claim_detect_2K
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:40.550082+00:00
-- url     : https://prove2.me/theorems/b6a0a90d-dde5-5cf9-a93c-8c557d33d706
-- title:
--   Claim, p. 52 — V corrects K errors iff it detects all error configurations of length 2K or less
-- statement:
--   Let $d\ge1$, $\mathcal H_1=\mathbb C^d$, and let $V:\mathcal H_1^{\otimes N}\to\mathcal H_1^{\otimes M}$ be an isometry. Then $V$ corrects $K$ errors, i.e. $V$ is an error correcting code for the error space $\mathfrak E=\operatorname{span}\{\mathfrak E(Z):|Z|\le K\}$ of (4.28), if and only if $V$ detects (4.30) every error configuration $Z$ of length $|Z|\le 2K$.
--
--   Differences from the source:
--   - encoding: output vertices $Y=\{N+1,\dots,N+M\}$, $Z\subset Y$ → `Z : Finset (Fin M)` of 0-based factor positions (position $m$ ↔ vertex $N+m+1$), length $|Z|$ → `Z.card`; reason: relabeling; same instances.
--   - encoding: channels and decoding channels → Kraus families, states → density matrices (as in `IsErrorCorrectingCode`); reason: Kraus form in finite dimension (Corollary 2.3.3); same instances.
--   - encoding: $\mathcal H_1=\mathbb C^d$ a $d$-level system → `0 < d`; reason: a $d$-level system has $d\ge1$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Claim (corrects K errors iff detects all configurations of length 2K), p. 52

import Mathlib
import Definitions.hex_57.hex_04.Def_KeylQIT_GraphCodes_errorSpace
import Definitions.hex_44.hex_3e.Def_KeylQIT_GraphCodes_IsErrorCorrectingCode
import Definitions.hex_14.hex_a6.Def_KeylQIT_GraphCodes_Detects

namespace KeylQIT.GraphCodes

open Matrix

/-- **Claim, p. 52** (Keyl, arXiv:quant-ph/0202122v1): "With Equation (4.27) it is easy to see that
`V` corrects `K` errors iff it detects all error configurations of length `2K` or less."

Let `V : (ℂ^d)^{⊗N} → (ℂ^d)^{⊗M}` be an isometry. Then `V` is an error correcting code for the error
space `𝔈 = span{𝔈(Z) : |Z| ≤ K}` ("`V` corrects `K` errors") iff `V` detects (4.30) every error
configuration `Z` of length `|Z| ≤ 2K`.

**Formalization Note.** `d ≥ 1` (`𝓗₁ = ℂ^d` is a `d`-level system). Error configurations are sets of
tensor-factor positions `Z : Finset (Fin M)` (the `m`-th factor is the output vertex `N + m + 1`). -/
theorem claim_detect_2K (d N M K : ℕ) (hd : 0 < d)
    (V : Matrix (Fin M → Fin d) (Fin N → Fin d) ℂ) (hV : Vᴴ * V = 1) :
    IsErrorCorrectingCode V (errorSpaceUpTo d M K) ↔
      ∀ Z : Finset (Fin M), Z.card ≤ 2 * K → Detects V Z := by sorry

end KeylQIT.GraphCodes
