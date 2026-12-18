-- Prove2me | Theorems.hex_8c.hex_83.Thm_ShadowIncapacity_theorem_S5
-- name    : ShadowIncapacity.theorem_S5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:04.985932+00:00
-- url     : https://prove2.me/theorems/8c83ac96-7e47-545b-99bf-695169ad21b8
-- title:
--   Theorem S5 — complete observable shadowing implies complete BKM domination
-- statement:
--   Let $N:A\to B$ and $M:A\to E$ be finite-dimensional quantum channels with $N(1_A)\succ0$ and $M(1_A)\succ0$ (S38). If $M$ provides complete observable shadowing of $N$, then $M\succeq_{cBKM}N$ (S39).
--
--   Differences from the source:
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
--   - encoding: g_σ(X) as the resolvent integral (S19) → the closed form Σ_{ij} X̃_ij X̃_ji (ln λ_i − ln λ_j)/(λ_i − λ_j) in an eigenbasis of σ (Eqs. (S44)–(S45)); reason: ∫_0^∞ ds/((λ_i+s)(λ_j+s)) = (ln λ_i − ln λ_j)/(λ_i − λ_j); same value at every faithful σ, the only σ used
--   - encoding: quantum channels (CPTP maps) → functions on matrices satisfying IsChannel (complex-linear, CP for every reference Fin r, TP); reason: Lean convention; same instances
-- source:
--   arXiv:2607.24693v3, Theorem S5, p. S9, PDF 18

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Theorem S5** (BKM domination from complete shadowing; arXiv:2607.24693v3, p. S9). Let
`N : A → B` and `M : A → E` be finite-dimensional quantum channels with `N(1_A) ≻ 0` and
`M(1_A) ≻ 0` (S38). If `M` provides complete observable shadowing of `N`, then `M ⪰_cBKM N` (S39). -/
theorem theorem_S5 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (N : SOp A B) (M : SOp A E) (hN : IsChannel N) (hM : IsChannel M)
    (hN1 : (N 1).PosDef) (hM1 : (M 1).PosDef) (hsh : CompleteShadowing M N) :
    CBKM M N := by sorry

end ShadowIncapacity
