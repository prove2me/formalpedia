-- Prove2me | Theorems.hex_8c.hex_8a.Thm_MoriSovereignty_proposition_4_I_connected_not_connected
-- name    : MoriSovereignty.proposition_4_I_connected_not_connected
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:30.076753+00:00
-- url     : https://prove2.me/theorems/8c8aefe5-7039-5184-b446-bdb249d5e98c
-- title:
--   Proposition 4 (corrected: assuming some vNM-rational $\succsim_0$ is sovereign) — on an $I$-connected, not connected $Y$, some sovereign $\succsim_0$ is not self-regarding utilitarian
-- statement:
--   Let $Y \subseteq X$ be $I$-connected but not connected, and let each $\succsim_i$ be vNM-rational on $\Delta(Y)$ with bounded index $u_i$ and mutually independent of $Y_i$ and $Y_{-i}$. Suppose that some vNM-rational preference on $\Delta(Y)$ (with a bounded index) satisfies individual sovereignty. Then there is a vNM-rational $\succsim_0$ on $\Delta(Y)$, with bounded index $u_0$, that satisfies individual sovereignty while, for every choice of decompositions $u_i = u_{i,i} + u_{i,-i}$ on $Y$, there are no $c \in \mathbb R$ and $b_i > 0$ with $u_0(x) = c + \sum_i b_i u_{i,i}(x_i)$ on $Y$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: lotteries Δ(X) (resp. Δ(Y)): probability distributions with finite support; ∫u dP the finite sum (footnote 2) → Lottery Ω: a PMF with finite support; Lottery.expect u P = Σ_{ω ∈ supp P} P(ω) u(ω); marginals are PMF pushforwards; reason: the same objects and the same expected utility
--   - encoding: ≿_i, ≿_0 vNM-rational with (bounded) utility indices u_i, u_0 → relations on lotteries given together with bounded indices u_i, u_0 (IsVNMIndex: bounded and EU-representing); reason: this is the paper's vNM-rationality with the index named, as the paper names it
--   - encoding: lotteries on Y; u_{i,i} : Y_i → ℝ, u_{i,-i}, u_{0,-i} : Y_{-i} → ℝ; marginals on Y_i, Y_{-i} → lotteries on the subtype ↥Y; subutility indices as functions on X_i, X_{-i}; marginals pushed forward into X_i, X_{-i}; reason: only values on Y_i, Y_{-i} enter, every function on Y_i (Y_{-i}) extends to X_i (X_{-i}), and pushforwards into X_{-i} are supported on Y_{-i}
--   - encoding: u_0 is a positive linear combination of {u_{i,i}} → ∃ c ∈ ℝ, a_i > 0 with u_0(x) = c + Σ_i a_i u_{i,i}(x_i); reason: u_0 is unique only up to positive affine maps and every proof drops the constant ('The c can be dropped', pp. 24, 31)
--   - reading: {u_{i,i}}: the self-regarding utilities of decompositions u_i = u_{i,i} + u_{i,-i} → the equivalence is stated for every family of decompositions u_i x = u_{i,i}(x_i) + u_{i,-i}(x_{-i}); reason: decompositions exist by mutual independence (Fishburn 1965/1967, Proposition 5) and the paper's claim does not depend on the choice
--   - correction: no hypothesis beyond mutual independence and Y I-connected but not connected → adds hex: some vNM-rational ≿_0' on Δ(Y) (bounded index) satisfies individual sovereignty; reason: as printed the claim is false (DISPROOF.md): n = 3, X_1 = X_2 = ℕ, X_3 = {0,1}, Y = {(k,k,0),(k+1,k,0)} ∪ {(5,5,1),(0,1,1)}, u_1 = x_1 − x_2, u_2 = x_2 − x_1, u_3 = x_3 satisfy every assumption, yet sovereignty forces u_0(k,k,0) = u_0(0,0,0) + k(d_1 + d_2) with d_1, d_2 > 0, so no vNM-rational (bounded-index) ≿_0 is sovereign; the paper's witness 1_B + Σ u_{j,j} (p. 31) is unbounded there. Excluded cases: exactly those in which no vNM-rational sovereign ≿_0 exists (e.g. infinite Y with unbounded self-regarding parts); whenever one exists the printed conclusion holds (it or 1_B plus it is a witness, by the argument of p. 32)
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Proposition 4, p. 17

import Mathlib
import Definitions.hex_ed.hex_e8.Def_MoriSovereignty_Constrained

namespace MoriSovereignty

/-- **Proposition 4** (arXiv:2606.25904v2, Proposition 4, p. 17). Suppose that each `≿_i` satisfies
mutual independence of `Y_i` and `Y_{-i}`, and that `Y` is `I`-connected but not connected. Then
there exists a `≿_0` that satisfies individual sovereignty but whose utility index `u_0` is not a
positive linear combination of `{u_{i,i}}_{i ∈ I}`.

**Formalization Note** `≿_0` is vNM-rational on `Δ(Y)` with a bounded index `u_0`, as everywhere in
the paper. "Not a positive linear combination" is the negation of `∃ c, b_i > 0` with
`u_0 = c + Σ_i b_i u_{i,i}` on `Y`, for every choice of decompositions `u_i = u_{i,i} + u_{i,-i}` on
`Y` (unique up to a constant here, since `Y` is `I`-connected).

**Correction** (corrected: some vNM-rational `≿_0` on `Δ(Y)` satisfies sovereignty). As printed the
proposition is false: vNM-rationality requires a bounded index (p. 5), and on an infinite `Y` every
sovereign index can be unbounded. Counterexample (`n = 3`, `X_1 = X_2 = ℕ`, `X_3 = {0, 1}`):
`Y = {(k,k,0), (k+1,k,0) : k ∈ ℕ} ∪ {(5,5,1), (0,1,1)}`, `u_1 = x_1 − x_2`, `u_2 = x_2 − x_1`,
`u_3 = x_3`. `Y` is `I`-connected and `(0,1,1)` has no one-coordinate neighbour, so `Y` is not
connected; each `u_i` is bounded on `Y` and additive (mutual independence). Sovereignty on the
lotteries `½(k+1,k,0) + ½(m,m,0)` vs `½(k,k,0) + ½(m+1,m,0)` (equal `−1` marginals, equal `u_1`) and
their analogues for individual 2 forces `u_0(k,k,0) = u_0(0,0,0) + k (d_1 + d_2)` with `d_1, d_2 > 0`,
so no bounded sovereign index exists. The hypothesis `hex` (some vNM-rational `≿_0` is sovereign)
removes exactly these cases: given such a bounded sovereign `u'_0`, either `u'_0` itself is not a
positive linear combination, or `1_B + u'_0` (for a `C`-block `B`) is bounded, sovereign and not one
(the argument of p. 32). -/
theorem proposition_4_I_connected_not_connected {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Nontrivial (X i)] (Y : Set (∀ j, X j)) (hI : IConnected Y) (hC : ¬ IsConnected Y)
    (r : ι → Pref Y) (u : ι → Y → ℝ) (hr : ∀ i, IsVNMIndex (r i) (u i))
    (hMI : ∀ i, MutualIndepOn Y (r i) i)
    (hex : ∃ (r0' : Pref Y) (u0' : Y → ℝ), IsVNMIndex r0' u0' ∧ SovereignOn Y r0' r) :
    ∃ (r0 : Pref Y) (u0 : Y → ℝ), IsVNMIndex r0 u0 ∧ SovereignOn Y r0 r ∧
      ∀ (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ),
        (∀ i, IsSubutilityDecompOn Y (u i) i (uii i) (uio i)) → ¬ IsPosLinCombOn Y u0 uii := by sorry

end MoriSovereignty
