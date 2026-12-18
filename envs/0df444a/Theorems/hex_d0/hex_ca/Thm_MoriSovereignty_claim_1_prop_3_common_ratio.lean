-- Prove2me | Theorems.hex_d0.hex_ca.Thm_MoriSovereignty_claim_1_prop_3_common_ratio
-- name    : MoriSovereignty.claim_1_prop_3_common_ratio
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:20.727675+00:00
-- url     : https://prove2.me/theorems/d0ca271f-d3fa-5a29-ac4a-9976d2e5fbeb
-- title:
--   Claim 1 (proof of Proposition 3) — common ratio of $u_{0,i}$- to $u_{i,i}$-differences across feasible pairs
-- statement:
--   Setting of the sufficiency proof of Proposition 3: $Y \subseteq X$, vNM preferences on $\Delta(Y)$ with bounded indices, each $\succsim_j$ mutually independent of $Y_j$ and $Y_{-j}$, $\succsim_0$ sovereign on $\Delta(Y)$; fix $i$ and decompositions $u_i = u_{i,i} + u_{i,-i}$ and $u_0 = u_{0,i} + u_{0,-i}$ on $Y$. For any $x_i, y_i, x_{-i}$ and $x'_i, y'_i, x'_{-i}$ with $(x_i,x_{-i}), (y_i,x_{-i}), (x'_i,x'_{-i}), (y'_i,x'_{-i}) \in Y$, $u_{i,i}(x_i) > u_{i,i}(y_i)$ and $u_{i,i}(x'_i) > u_{i,i}(y'_i)$:
--   $$\frac{u_{0,i}(x_i) - u_{0,i}(y_i)}{u_{i,i}(x_i) - u_{i,i}(y_i)} = \frac{u_{0,i}(x'_i) - u_{0,i}(y'_i)}{u_{i,i}(x'_i) - u_{i,i}(y'_i)}.$$
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: lotteries Δ(X) (resp. Δ(Y)): probability distributions with finite support; ∫u dP the finite sum (footnote 2) → Lottery Ω: a PMF with finite support; Lottery.expect u P = Σ_{ω ∈ supp P} P(ω) u(ω); marginals are PMF pushforwards; reason: the same objects and the same expected utility
--   - encoding: ≿_i, ≿_0 vNM-rational with (bounded) utility indices u_i, u_0 → relations on lotteries given together with bounded indices u_i, u_0 (IsVNMIndex: bounded and EU-representing); reason: this is the paper's vNM-rationality with the index named, as the paper names it
--   - encoding: lotteries on Y; u_{i,i} : Y_i → ℝ, u_{i,-i}, u_{0,-i} : Y_{-i} → ℝ; marginals on Y_i, Y_{-i} → lotteries on the subtype ↥Y; subutility indices as functions on X_i, X_{-i}; marginals pushed forward into X_i, X_{-i}; reason: only values on Y_i, Y_{-i} enter, every function on Y_i (Y_{-i}) extends to X_i (X_{-i}), and pushforwards into X_{-i} are supported on Y_{-i}
--   - reading: Claim 1 stated inside the sufficiency proof of Proposition 3 → hypotheses of that proof: mutual independence on Y, sovereignty, and the decompositions of u_i and u_0 for the fixed i; reason: the claim refers to the proof's objects (PDF p. 29)
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Claim 1 (proof of Proposition 3), p. 29

import Mathlib
import Definitions.hex_ed.hex_e8.Def_MoriSovereignty_Constrained

namespace MoriSovereignty

/-- **Claim 1 (proof of Proposition 3)** (arXiv:2606.25904v2, Claim 1, p. 29). Consider any
`x_i, y_i, x_{-i}` and `x'_i, y'_i, x'_{-i}` for which `(x_i, x_{-i}), (y_i, x_{-i}),
(x'_i, x'_{-i}), (y'_i, x'_{-i}) ∈ Y`, `u_{i,i}(x_i) > u_{i,i}(y_i)` and
`u_{i,i}(x'_i) > u_{i,i}(y'_i)`. Then
`[u_{0,i}(x_i) − u_{0,i}(y_i)] / [u_{i,i}(x_i) − u_{i,i}(y_i)]
   = [u_{0,i}(x'_i) − u_{0,i}(y'_i)] / [u_{i,i}(x'_i) − u_{i,i}(y'_i)]`.

**Formalization Note** The claim is stated with the hypotheses of the proof it sits in (sufficiency
of Proposition 3, p. 29): vNM preferences on `Δ(Y)` with bounded indices, each `≿_j` mutually
independent of `Y_j` and `Y_{-j}`, `≿_0` sovereign on `Δ(Y)`, and, for the fixed individual `i`,
decompositions `u_i = u_{i,i} + u_{i,-i}` and `u_0 = u_{0,i} + u_{0,-i}` on `Y`. -/
theorem claim_1_prop_3_common_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Nontrivial (X i)] (Y : Set (∀ j, X j))
    (r0 : Pref Y) (u0 : Y → ℝ) (h0 : IsVNMIndex r0 u0)
    (r : ι → Pref Y) (u : ι → Y → ℝ) (hr : ∀ j, IsVNMIndex (r j) (u j))
    (hMI : ∀ j, MutualIndepOn Y (r j) j) (hsov : SovereignOn Y r0 r)
    (i : ι) (uii : X i → ℝ) (uio : Others X i → ℝ) (hdec : IsSubutilityDecompOn Y (u i) i uii uio)
    (u0i : X i → ℝ) (u0o : Others X i → ℝ) (hdec0 : IsSubutilityDecompOn Y u0 i u0i u0o)
    (xi yi xi' yi' : X i) (xo xo' : Others X i)
    (h1 : joinAt i xi xo ∈ Y) (h2 : joinAt i yi xo ∈ Y)
    (h3 : joinAt i xi' xo' ∈ Y) (h4 : joinAt i yi' xo' ∈ Y)
    (hlt : uii yi < uii xi) (hlt' : uii yi' < uii xi') :
    (u0i xi - u0i yi) / (uii xi - uii yi) = (u0i xi' - u0i yi') / (uii xi' - uii yi') := by sorry

end MoriSovereignty
