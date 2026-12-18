-- Prove2me | Theorems.hex_98.hex_b9.Thm_MoriSovereignty_theorem_3_constrained_connected
-- name    : MoriSovereignty.theorem_3_constrained_connected
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:22.584485+00:00
-- url     : https://prove2.me/theorems/98b9baa9-ffa3-5fff-8d16-ea0c7dfa3fe0
-- title:
--   Theorem 3 — on a connected $Y$: sovereignty $\iff$ $u_0$ is a positive linear combination of $\{u_{i,i}\}$ on $Y$
-- statement:
--   Let $Y \subseteq X$ be connected and let $\succsim_0$, $\succsim_i$ be vNM-rational on $\Delta(Y)$ with bounded indices $u_0$, $u_i$, each $\succsim_i$ mutually independent of $Y_i$ and $Y_{-i}$. For any subutility indices with $u_i(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})$ on $Y$: $\succsim_0$ satisfies individual sovereignty if and only if there are $c \in \mathbb R$ and $b_i > 0$ with $u_0(x) = c + \sum_i b_i u_{i,i}(x_i)$ for all $x \in Y$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: lotteries Δ(X) (resp. Δ(Y)): probability distributions with finite support; ∫u dP the finite sum (footnote 2) → Lottery Ω: a PMF with finite support; Lottery.expect u P = Σ_{ω ∈ supp P} P(ω) u(ω); marginals are PMF pushforwards; reason: the same objects and the same expected utility
--   - encoding: ≿_i, ≿_0 vNM-rational with (bounded) utility indices u_i, u_0 → relations on lotteries given together with bounded indices u_i, u_0 (IsVNMIndex: bounded and EU-representing); reason: this is the paper's vNM-rationality with the index named, as the paper names it
--   - encoding: lotteries on Y; u_{i,i} : Y_i → ℝ, u_{i,-i}, u_{0,-i} : Y_{-i} → ℝ; marginals on Y_i, Y_{-i} → lotteries on the subtype ↥Y; subutility indices as functions on X_i, X_{-i}; marginals pushed forward into X_i, X_{-i}; reason: only values on Y_i, Y_{-i} enter, every function on Y_i (Y_{-i}) extends to X_i (X_{-i}), and pushforwards into X_{-i} are supported on Y_{-i}
--   - encoding: u_0 is a positive linear combination of {u_{i,i}} → ∃ c ∈ ℝ, a_i > 0 with u_0(x) = c + Σ_i a_i u_{i,i}(x_i); reason: u_0 is unique only up to positive affine maps and every proof drops the constant ('The c can be dropped', pp. 24, 31)
--   - reading: {u_{i,i}}: the self-regarding utilities of decompositions u_i = u_{i,i} + u_{i,-i} → the equivalence is stated for every family of decompositions u_i x = u_{i,i}(x_i) + u_{i,-i}(x_{-i}); reason: decompositions exist by mutual independence (Fishburn 1965/1967, Proposition 5) and the paper's claim does not depend on the choice
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Theorem 3, p. 16

import Mathlib
import Definitions.hex_ed.hex_e8.Def_MoriSovereignty_Constrained

namespace MoriSovereignty

/-- **Theorem 3** (arXiv:2606.25904v2, Theorem 3, p. 16). Suppose that each `≿_i` satisfies mutual
independence of `Y_i` and `Y_{-i}`, and that `Y` is connected. `≿_0` satisfies individual
sovereignty if and only if `u_0` is a positive linear combination of `{u_{i,i}}_{i ∈ I}`.

**Formalization Note** `Y ⊆ X` is any set of feasible outcomes; preferences are relations on
finitely supported lotteries over `Y` with bounded vNM indices `u_i, u_0 : Y → ℝ`. The
self-regarding utilities are any decompositions `u_i = u_{i,i} + u_{i,-i}` on `Y` (which exist by
Fishburn 1967); the equivalence is stated for every such choice. The conclusion is
`u_0 = c + Σ_i b_i u_{i,i}` on `Y` with `b_i > 0` and an explicit constant `c` (dropped in the
paper, p. 31). -/
theorem theorem_3_constrained_connected {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Nontrivial (X i)] (Y : Set (∀ j, X j)) (hY : IsConnected Y)
    (r0 : Pref Y) (u0 : Y → ℝ) (h0 : IsVNMIndex r0 u0)
    (r : ι → Pref Y) (u : ι → Y → ℝ) (hr : ∀ i, IsVNMIndex (r i) (u i))
    (hMI : ∀ i, MutualIndepOn Y (r i) i)
    (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ)
    (hdec : ∀ i, IsSubutilityDecompOn Y (u i) i (uii i) (uio i)) :
    SovereignOn Y r0 r ↔ IsPosLinCombOn Y u0 uii := by sorry

end MoriSovereignty
