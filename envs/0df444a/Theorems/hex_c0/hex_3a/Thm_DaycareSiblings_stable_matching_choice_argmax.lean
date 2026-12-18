-- Prove2me | Theorems.hex_c0.hex_3a.Thm_DaycareSiblings_stable_matching_choice_argmax
-- name    : DaycareSiblings.stable_matching_choice_argmax
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:40.079585+00:00
-- url     : https://prove2.me/theorems/c03a1744-ad1d-5890-bba3-f4fb2ffae10a
-- title:
--   Section 5.3 — a stable matching makes each family's tuple the unique utility maximizer of its personalized choice set (corrected: negative-score applicants only in full cells)
-- statement:
--   Let $\mu$ be stable (Definition 1) for the strict preferences represented by the utilities $u_{f,\delta}$ (Assumption 1). Then for every family $f$:
--   - if each applying child $c\in C(f)$ with a negative score $e_c<0$ is matched into a full cell ($|\mu^{-1}(\mu(c),G(c))\cap\mathcal C|=Q(\mu(c),G(c))$; this holds in particular when all scores are nonnegative, as the paper's point totals are), the observed tuple $\mu(f)$ lies in the personalized choice set $\mathcal A_f(e_f,\mu)$;
--   - $\mu(f)$ beats every other element of the choice set: $u_{f,\delta}<u_{f,\mu(f)}$ for every $\delta\in\mathcal A_f(e_f,\mu)$ with $\delta\ne\mu(f)$ (no score hypothesis needed).
--
--   That is, $\mu(f)=\arg\max_{\delta\in\mathcal A_f(e_f,\mu)}u_{f,\delta}$.
--
--   Differences from the source:
--   - correction: μ(f) = arg max_{δ ∈ 𝒜_f(e_f, μ)} u_{f,δ} for every stable μ and every family → hypothesis on the membership clause only: every applying child c of f with e_c < 0 is in a full cell, |μ⁻¹(μ(c), G(c)) ∩ 𝒞| = Q(μ(c), G(c)); the maximality clause is unconditional; reason: an under-subscribed cell has cutoff 0, so an applying child with e_c < 0 placed there makes μ(f) ∉ 𝒜_f(e_f, μ) although μ is stable (Lean counterexample in the sanity module, DISPROOF.md §1); in a full cell the cutoff is a minimum over a set containing e_c, so nothing else fails and the hypothesis excludes exactly the counterexample cases; the paper's scores are point totals plus a tie-break in [0, 1) (pp. 8, 28), which satisfy it
--   - reading: strict preferences ≻_f (Definition 1) represented by u_{f,δ} (Assumption 1) → hstrict: δ ↦ u_{f,δ} injective for every f; δ ≻_f δ′ ⇔ u_{f,δ′} < u_{f,δ}; reason: a preference represented by a utility is strict exactly when the utility is injective (footnote 16)
--   - reading: feasible matching (used but not defined) → IsFeasible: a matching with |μ⁻¹(d, g) ∩ 𝒞| ≤ Q(d, g) for all d, g; reason: the capacity reading under which the cutoff P_{d,g}(μ) is defined for every cell
--   - reading: P_{d,g}(μ) for a full cell with Q(d, g) = 0 (minimum of the empty set) and for parental care (Q not given) → min ∅ = +∞ in WithTop ℝ; Q(0, g) = ∞, so parental care has cutoff 0; reason: a cell with no seats admits no one; parental care is not capacity constrained
--   - generalization: u_{f,δ} of equation (1) → an arbitrary real utility u f on the tuples of f; reason: the implication uses only stability for the preferences that u represents; equation (1) at any realization of (ν_f, ε_f) is an instance
--   - encoding: tuples δ ∈ 𝒟^{|C̄(f)|} and μ(f) = arg max → maps from f's children to D; membership in 𝒜_f together with u δ < u μ(f) for all other δ ∈ 𝒜_f; reason: same tuples; this is the statement that μ(f) is the unique maximizer
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Discrete-choice implication of stability (Section 5.3), p. 18

import Mathlib
import Definitions.hex_ed.hex_c3.Def_DaycareSiblings_Market

/-!
# Discrete-choice implication of stability (Section 5.3)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Discrete-choice implication of stability
(Section 5.3), p. 18 (PDF 19), with Definition 1 and Assumption 1, p. 17.

"Let `𝒜_f(e_f, μ) ⊆ 𝒟^{|C̄(f)|}` denote the collection of tuples `δ` of daycares such that
`δ(c) = D̄(c)` for all `c ∈ C̄(f) \ C(f)` and `e_c ≥ P_{δ(c),G(c)}(μ)` for all `c ∈ C(f)`. Then an
implication of a stable matching `μ` is that family `f` chooses the tuple that maximizes its utility
among the elements of `𝒜_f(e_f, μ)`: `μ(f) = arg max_{δ ∈ 𝒜_f(e_f, μ)} u_{f,δ}`."
-/

namespace DaycareSiblings

open Market

/-- **Discrete-choice implication of stability** (Section 5.3, p. 18).

Let `μ` be stable (Definition 1) for the preference profile represented by the utilities `u_{f,δ}`
(Assumption 1), the preferences being strict (`δ ↦ u_{f,δ}` injective for every family). Then for
every family `f` the observed tuple `μ(f)` lies in the personalized choice set `𝒜_f(e_f, μ)` (under the
score hypothesis below) and is its unique `u_f`-maximizer: every other `δ ∈ 𝒜_f(e_f, μ)` has lower utility.

Correction (membership clause only; unique maximality needs no extra hypothesis): membership fails when an applying child of `f` with a negative score `e_c < 0` sits in
an under-subscribed cell (cutoff `0`). The hypothesis excludes exactly that case: every applying
child of `f` with `e_c < 0` is in a full cell `|μ⁻¹(μ(c), G(c)) ∩ 𝒞| = Q(μ(c), G(c))`. It holds in
particular when all scores are nonnegative, as the paper's point totals are (pp. 8, 28). -/
theorem stable_matching_choice_argmax {D C F : Type*} [DecidableEq D] (M : Market D C F)
    (u : ∀ f : F, (M.Kids f → D) → ℝ) (hstrict : ∀ f, Function.Injective (u f))
    (μ : C → D) (hstable : M.IsStable (M.prefOfUtility u) μ) (f : F) :
    ((∀ c : M.Kids f, c.1 ∈ M.applying → M.score c.1 < 0 →
        (M.cellCount μ (μ c.1) (M.grade c.1) : ℕ∞) = M.capacity (μ c.1) (M.grade c.1)) →
      M.familyTuple μ f ∈ M.choiceSet μ f) ∧
      ∀ δ ∈ M.choiceSet μ f, δ ≠ M.familyTuple μ f → u f δ < u f (M.familyTuple μ f) := by sorry

end DaycareSiblings
