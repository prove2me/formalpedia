-- Prove2me | Theorems.hex_53.hex_2e.Thm_MoriSovereignty_proposition_5_subjective_mutual_independence
-- name    : MoriSovereignty.proposition_5_subjective_mutual_independence
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:48.156659+00:00
-- url     : https://prove2.me/theorems/532eb6d8-5a82-5d9f-8f02-d302e23412bd
-- title:
--   Proposition 5 — Savage mutual independence $\iff$ $u_i = u_{i,i}+u_{i,-i}$, unique up to opposite constants
-- statement:
--   Let $\succsim_i$ be SEU-rational with utility $u_i$ and nonatomic belief $\pi_i$. Then $\succsim_i$ satisfies mutual independence of $X_i$ and $X_{-i}$ (Definition 6) if and only if there are $u_{i,i} : X_i \to \mathbb R$ and $u_{i,-i} : X_{-i} \to \mathbb R$ with $u_i(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})$ for all $x \in X$. Furthermore, for a given $u_i$ and one such decomposition, a pair $(u'_{i,i}, u'_{i,-i})$ is a decomposition of $u_i$ if and only if $u'_{i,i} = u_{i,i} + c$ and $u'_{i,-i} = u_{i,-i} - c$ for some $c \in \mathbb R$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: countably additive nonatomic probability measure π on Σ → a Mathlib probability Measure with IsNonatomic (every measurable set of positive measure has a measurable subset of strictly smaller positive measure); reason: the standard meaning used by Lyapunov and Dubins–Spanier (pp. 33–34); Mathlib measures are countably additive
--   - encoding: acts F = Σ-measurable maps S → X; preferences ≿ ⊆ F × F; X, X_{-i} with product σ-algebras → ActPref on all maps S → X, compared only on Measurable acts; MeasurableSpace.pi on X and X_{-i}; P^{f,i} = (π_i).map f; reason: the same acts, the same induced distributions
--   - reading: subutility indices are unique up to simultaneous transformations u′_{i,i} = u_{i,i} + c, u′_{i,-i} = u_{i,-i} − c for any c → given one decomposition, a pair is a decomposition iff it is such a transformation for some c; reason: both halves of 'unique up to … for any c ∈ R': every decomposition is a shift, and every shift is a decomposition
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Proposition 5, p. 19

import Mathlib
import Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage

namespace MoriSovereignty

open MeasureTheory

/-- **Proposition 5** (arXiv:2606.25904v2, Proposition 5, p. 19). `≿_i` satisfies mutual
independence of `X_i` and `X_{-i}` if and only if there exist subutility indices
`u_{i,i} : X_i → ℝ` and `u_{i,-i} : X_{-i} → ℝ` such that `u_i(x) = u_{i,i}(x_i) + u_{i,-i}(x_{-i})`
for any `x ∈ X`. Furthermore, for a given `u_i`, subutility indices `u_{i,i}` and `u_{i,-i}` are
unique up to simultaneous transformations `u'_{i,i} = u_{i,i} + c` and `u'_{i,-i} = u_{i,-i} − c`
for any `c ∈ ℝ`.

**Formalization Note** Savage setting of §5: `≿_i` is SEU-rational with utility `u_i` and nonatomic
belief `π_i`, and mutual independence is Definition 6 (over acts). The uniqueness clause is stated
as: for any decomposition `(u_{i,i}, u_{i,-i})` of `u_i`, a pair `(u'_{i,i}, u'_{i,-i})` is a
decomposition of `u_i` iff it is such a simultaneous transformation for some `c ∈ ℝ`. -/
theorem proposition_5_subjective_mutual_independence {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (ri : ActPref S X) (ui : (∀ j, X j) → ℝ) (πi : Measure S) (h : IsSEU ri ui πi) (i : ι) :
    (MutualIndepActs ri πi i ↔
        ∃ (uii : X i → ℝ) (uio : Others X i → ℝ), IsSubutilityDecomp ui i uii uio) ∧
      ∀ (uii : X i → ℝ) (uio : Others X i → ℝ), IsSubutilityDecomp ui i uii uio →
        ∀ (uii' : X i → ℝ) (uio' : Others X i → ℝ),
          (IsSubutilityDecomp ui i uii' uio' ↔
            ∃ c : ℝ, (∀ xi, uii' xi = uii xi + c) ∧ (∀ xo, uio' xo = uio xo - c)) := by sorry

end MoriSovereignty
