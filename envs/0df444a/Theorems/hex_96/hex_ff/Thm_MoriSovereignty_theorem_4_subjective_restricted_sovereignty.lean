-- Prove2me | Theorems.hex_96.hex_ff.Thm_MoriSovereignty_theorem_4_subjective_restricted_sovereignty
-- name    : MoriSovereignty.theorem_4_subjective_restricted_sovereignty
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:04.224177+00:00
-- url     : https://prove2.me/theorems/96ff0b25-12ce-5c6c-838e-54e8134efde1
-- title:
--   Theorem 4 — restricted sovereignty $\iff$ $u_0$ positive linear combination of $\{u_{i,i}\}$ and $\pi_0$ affine combination of $\{\pi_i\}$
-- statement:
--   Savage setting: states $(S, \Sigma)$, measurable outcome spaces $X_i$ (each with at least two outcomes), $X$ with the product σ-algebra. Let society $\succsim_0$ and every $\succsim_i$ be SEU-rational with nonconstant bounded measurable utilities $u_0$, $u_i$ and nonatomic probability beliefs $\pi_0$, $\pi_i$. Suppose each $\succsim_i$ satisfies mutual independence of $X_i$ and $X_{-i}$ (Definition 6) and minimal self-interest holds. Then for any subutility indices with $u_i(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})$: $\succsim_0$ satisfies restricted individual sovereignty if and only if (i) $u_0(x) = c + \sum_i w_i u_{i,i}(x_i)$ for some $c \in \mathbb R$ and $w_i > 0$, and (ii) $\pi_0(E) = \sum_i \theta_i \pi_i(E)$ for every $E \in \Sigma$, for some real $\theta_i$ with $\sum_i \theta_i = 1$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: countably additive nonatomic probability measure π on Σ → a Mathlib probability Measure with IsNonatomic (every measurable set of positive measure has a measurable subset of strictly smaller positive measure); reason: the standard meaning used by Lyapunov and Dubins–Spanier (pp. 33–34); Mathlib measures are countably additive
--   - encoding: acts F = Σ-measurable maps S → X; preferences ≿ ⊆ F × F; X, X_{-i} with product σ-algebras → ActPref on all maps S → X, compared only on Measurable acts; MeasurableSpace.pi on X and X_{-i}; P^{f,i} = (π_i).map f; reason: the same acts, the same induced distributions
--   - encoding: u_0 is a positive linear combination of {u_{i,i}} → ∃ c ∈ ℝ, a_i > 0 with u_0(x) = c + Σ_i a_i u_{i,i}(x_i); reason: u_0 is unique only up to positive affine maps and every proof drops the constant ('The c can be dropped', pp. 24, 31)
--   - reading: {u_{i,i}}: the self-regarding utilities of decompositions u_i = u_{i,i} + u_{i,-i} → the equivalence is stated for every family of decompositions u_i x = u_{i,i}(x_i) + u_{i,-i}(x_{-i}); reason: decompositions exist by mutual independence (Fishburn 1965/1967, Proposition 5) and the paper's claim does not depend on the choice
--   - encoding: π_0 is an affine combination of {π_i} → ∃ θ : ι → ℝ, Σ θ_i = 1 and (π_0 E).toReal = Σ θ_i (π_i E).toReal for every measurable E; reason: probabilities are finite reals; θ may be negative ('affine')
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Theorem 4, p. 20

import Mathlib
import Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage

namespace MoriSovereignty

open MeasureTheory

/-- **Theorem 4** (arXiv:2606.25904v2, Theorem 4, p. 20). Suppose that each `≿_i` satisfies mutual
independence of `X_i` and `X_{-i}` and that minimal self-interest holds. `≿_0` satisfies restricted
individual sovereignty if and only if `u_0` is a positive linear combination of `{u_{i,i}}_{i ∈ I}`
and `π_0` is an affine combination of `{π_i}_{i ∈ I}`.

**Formalization Note** Savage setting: a measurable space of states `(S, Σ)`, measurable outcome
spaces `X i` (each with at least two elements) and the product σ-algebra on `X`. Every individual and
society is SEU-rational (nonconstant bounded measurable utility, nonatomic probability belief).
The self-regarding utilities are any decompositions `u_i = u_{i,i} + u_{i,-i}` (they exist by
Proposition 5); the equivalence is stated for every such choice. "Positive linear combination"
carries an explicit constant `c` (dropped in the paper, p. 34); "affine combination" is
`π_0(E) = Σ_i θ_i π_i(E)` for every event with real (possibly negative) `θ_i`, `Σ_i θ_i = 1`;
probabilities are compared as real numbers (`ENNReal.toReal`, all finite). -/
theorem theorem_4_subjective_restricted_sovereignty {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (hMI : ∀ i, MutualIndepActs (r i) (π i) i) (hMSI : MinimalSelfInterest r)
    (uii : ∀ i, X i → ℝ) (uio : ∀ i, Others X i → ℝ)
    (hdec : ∀ i, IsSubutilityDecomp (u i) i (uii i) (uio i)) :
    RestrictedSovereign r0 r π ↔
      (IsPosLinComb u0 uii ∧
        ∃ θ : ι → ℝ, ∑ i, θ i = 1 ∧
          ∀ E : Set S, MeasurableSet E → (π0 E).toReal = ∑ i, θ i * (π i E).toReal) := by sorry

end MoriSovereignty
