-- Prove2me | Theorems.hex_77.hex_1d.Thm_BoundInfo_proposition_F_1
-- name    : BoundInfo.proposition_F_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:01.814223+00:00
-- url     : https://prove2.me/theorems/771d2716-235a-5a5c-9c03-f01154aaf821
-- title:
--   Proposition F.1: $I(X;Y{\downarrow}Z)=0$ iff some finite channel $Z\to W$ gives $X\perp\!\!\!\perp Y\mid W$
-- statement:
--   For every law of $(X,Y,Z)$ on finite alphabets: $I(X;Y{\downarrow}Z)=0$ if and only if there is a channel from $Z$ to a finite alphabet $W$ with $X\perp\!\!\!\perp Y\mid W$. (The paper proves "⟹" and notes that the converse is immediate; both directions are stated.)
--
--   Differences from the source:
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - encoding: a finite channel Z → W → a channel κ : Z → Fin k → ℝ for some k; reason: every finite alphabet is some Fin k
--   - encoding: random variables and channels of the paper → laws and stochastic matrices as real functions on finite types with IsLaw / IsChannel hypotheses; reason: Lean representation; same objects
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Proposition F.1, p. 12

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Proposition F.1 (Zero intrinsic information and conditional independence),
arXiv:2607.25838v2, p. 12: for finite `X, Y, Z`, if `I(X;Y↓Z) = 0` then some finite channel
`Z → W` makes `X ⊥⊥ Y | W`; the converse is immediate. Both directions are stated. -/
theorem proposition_F_1 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X × Y × Z → ℝ) (hP : IsLaw P) :
    intrinsicInfo P = 0 ↔
      ∃ (k : ℕ) (κ : Z → Fin k → ℝ), IsChannel κ ∧ CondIndep (degrade P κ) := by sorry

end BoundInfo
