-- Prove2me | Theorems.hex_cb.hex_16.Thm_Kyprianou_Ch08_StageB_p2m87ex_last_negative_visit_measurable
-- name    : Kyprianou.Ch08.StageB.p2m87ex_last_negative_visit_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T10:48:39.928912+00:00
-- url     : https://prove2.me/theorems/cb16ddf8-4b96-59b6-b0fa-8d0f42d06c42
-- title:
--   The platform's own last exit event is a measurable set of the sample space
-- statement:
--   The platform's own last exit event is a measurable set of the sample space.
--
--   Let $(\Omega, \mathcal{F})$ be a measurable space, let $X: [0,\infty) \to \Omega \to \mathbb{R}$ be a path family whose time slices $s \mapsto X(s)(\omega)$ are $\mathcal{F}$-measurable and whose sample paths are right-continuous, and let $t \ge 0$.  Then
--
--   $$\{\omega \in \Omega \mid \texttt{lastNegativeVisit}\ X(\omega) \le t\} \in \mathcal{F}.$$
--
--   This is the platform's own last exit clock, in the platform's own vocabulary.  `Kyprianou.Ch08.lastNegativeVisit` is defined as
--
--   $$\operatorname{sSup}\{\, u : \mathrm{WithTop}\,\mathbb{R}_{\ge 0} \mid \exists v > 0,\ (v) = u \wedge X(v)(\omega) < 0\,\},$$
--
--   the supremum of the strictly positive times at which the path is strictly negative.  The statement proved here says that the event "this last exit has happened by time $t$" is a measurable event of the sample space.
--
--   **The empty-set convention.**  Two facts about the platform's definition matter, and the first one corrects a reading that appears in the platform's own round-9 companion node `p2m87ex_last_exit_measurable` (theorem `d9581da0-5bbb-5020-85f6-23d4732785d9`).  That node's documentation says that the platform's `lastNegativeVisit` "fixes the convention $\sup \varnothing = \infty$", so that its event $\{\tau^- \le t\}$ differs from the convention-free last exit event.  That is **not** the convention the platform implements.  On `WithTop ℝ≥0` the supremum of the empty set is $\bot = 0$, not $\top$: the `SupSet (WithTop α)` instance computes `sSup ∅ = ↑(sSup ∅) = ↑⊥ = 0`, and the platform's own proved node `p2m810_no_downcrossing_last_exit_zero` (theorem `9d0ed614-19a3-4877-9fea-3e45db13d216`) confirms it, asserting `lastExitShifted f y () = 0` — and `lastExitShifted X y ω` is *definitionally* `lastNegativeVisit (shifted X y) ω` — exactly when the path never goes below zero.  The definition's own docstring is right and the round-9 node's docstring is wrong: *"sup of strictly positive $t$ with $X_t<0$, with sup(empty) = 0"*.
--
--   **Consequence.**  With the convention `sup ∅ = 0`, the platform's event does **not** differ from the convention-free last exit event; the two agree on every path, including the never-negative ones.  Concretely, for every path $\omega$ and every $t \ge 0$,
--
--   $$\texttt{lastNegativeVisit}\ X(\omega) \le t \quad\Longleftrightarrow\quad X(s)(\omega) \ge 0 \text{ for every } s > t.$$
--
--   So the statement proved here is the round-9 companion statement `p2m87ex_last_exit_measurable` written in the platform's own vocabulary, and its proof is that companion statement's argument.
--
--   **The mathematical role.**  Kyprianou (2006) uses the last exit time throughout Chapter 8 — in particular in Exercise 8.10(iii), where the discounted last exit of the path continued from a first passage time is compared with the discounted last exit of a fresh copy of the process — and in every such use the event $\{\tau^- \le t\}$ has to be measurable at time $t$.  The platform's `SpectrallyNegativeModel` cannot pose the question, because it carries no filtration and, through `IsLevyProcess`, no measurability of the path.
--
--   **The proof.**  Two ingredients, both from `Kyprianou_Ch08_MeasurablePaths`.
--
--   First, measurability of the time slices makes each event $\{\omega \mid X(s)(\omega) < 0\}$ measurable for a fixed $s$.
--
--   Second, and essentially, right-continuity is what makes the *last exit* event measurable.  The complement of the last exit event is
--
--   $$\{\omega \mid \exists s > t,\ X(s)(\omega) < 0\},$$
--
--   an *uncountable* union of measurable events, which a $\sigma$-algebra does not close under.  Right-continuity repairs it: if the path is strictly negative at a time $s$, then it is strictly negative on a whole right-neighbourhood of $s$, and that neighbourhood contains a rational time.  Hence
--
--   $$\{\omega \mid \exists s > t,\ X(s)(\omega) < 0\} = \{\omega \mid \exists r \in \mathbb{Q},\ t < r \wedge X(r)(\omega) < 0\},$$
--
--   a *countable* union of measurable events, whose complement — the last exit event — is measurable.
--
--   *Formalization note.*  The right-continuity hypothesis is stated in the $\varepsilon$-$\delta$ form $\forall t, \forall \omega, \forall \eta > 0, \exists \delta > 0, \forall s,\ t < s < t + \delta \Rightarrow |X(s)(\omega) - X(t)(\omega)| < \eta$, which is exactly pointwise right-continuity of the map $s \mapsto X(s)(\omega)$ and is the form in which it is used.
-- source:
--   Kyprianou (2006), exact original 382-page edition, SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf; Chapter 8, the last exit time and its use in Exercise 8.10(iii). Repair twin of theorem d9581da0-5bbb-5020-85f6-23d4732785d9 in the platform's own `lastNegativeVisit` vocabulary.

import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- **The platform's own last exit event is a measurable set of the sample space.**

For a path family `X : ℝ≥0 → Ω → ℝ` whose time slices are measurable and whose
sample paths are right-continuous, the event

  `{ω | lastNegativeVisit X ω ≤ t}`

— the event that the platform's `lastNegativeVisit` has happened by time `t` — is a
measurable set of `Ω`, for every `t ≥ 0`.

`lastNegativeVisit X ω` is the supremum, in `WithTop ℝ≥0`, of the set of *strictly
positive* times at which the path is strictly negative.  The platform's convention for
the empty set is `sSup ∅ = ⊥ = 0`: a path that is never negative at a positive time has
last exit time `0`, not `∞`.  (The platform's own proved node
`p2m810_no_downcrossing_last_exit_zero`, theorem
`9d0ed614-19a3-4877-9fea-3e45db13d216`, asserts exactly this: `lastExitShifted` —
which is definitionally `lastNegativeVisit` — is `0` when the path never goes below
zero.)  With that convention the platform's event coincides exactly with the
convention-free last exit event "the path has no negative visit after `t`", so the
statement proved here is the round-9 companion statement
`p2m87ex_last_exit_measurable` written in the platform's own vocabulary.

The measurability is the classical rational-detection argument: the complement of the
last exit event is `{ω | ∃ s > t, X s ω < 0}`, an *uncountable* union of measurable
events, which a σ-algebra does not close under.  Right-continuity repairs it, because a
strictly negative path at a time `s` is strictly negative on a whole right-neighbourhood
of `s`, and that neighbourhood contains a rational time; hence
`{ω | ∃ s > t, X s ω < 0} = {ω | ∃ r ∈ ℚ, t < r ∧ X r ω < 0}`, a *countable* union of
measurable events, whose complement is measurable. -/
theorem Kyprianou.Ch08.StageB.p2m87ex_last_negative_visit_measurable
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hX : HasMeasurableRightContinuousPaths X) :
    MeasurableSet {ω : Ω | lastNegativeVisit X ω ≤ (t : WithTop ℝ≥0)} := by
  sorry
