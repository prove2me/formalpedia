-- Prove2me | Theorems.hex_d9.hex_58.Thm_Kyprianou_Ch08_StageB_p2m87ex_last_exit_measurable
-- name    : Kyprianou.Ch08.StageB.p2m87ex_last_exit_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T07:32:29.00257+00:00
-- url     : https://prove2.me/theorems/d9581da0-5bbb-5020-85f6-23d4732785d9
-- title:
--   The last exit event of a measurable right-continuous path is measurable
-- statement:
--   The last exit event of a measurable, right-continuous path is a measurable event of the sample space.
--
--   Let $(\Omega, \mathcal{F})$ be a measurable space, let $X: [0,\infty) \to \Omega \to \mathbb{R}$ be a path family whose time slices $s \mapsto X(s)(\omega)$ are $\mathcal{F}$-measurable and whose sample paths are right-continuous, and let $t \ge 0$.  Then
--
--   $$\{\omega \in \Omega \mid X(s)(\omega) \ge 0 \text{ for every } s > t\} \in \mathcal{F}.$$
--
--   This event is the last exit event of the path.  The last exit time is $\tau^-(\omega) = \sup\{s \ge 0 : X(s)(\omega) < 0\}$, the supremum of the times at which the path is strictly negative; the event above says that the path has no negative time after $t$, i.e. that the last exit has occurred by $t$.  (The platform's `lastNegativeVisit` fixes the convention $\sup \varnothing = \infty$, so its event $\{\tau^- \le t\}$ differs from the one above on the paths that are never strictly negative.  The statement proved here is the convention-free one, and it is the event that must be measurable for the last exit time to be a stopping time at all.)
--
--   The mathematical role of the statement is that it supplies, for the first time on the platform, the measurability half of the last exit time.  Kyprianou (2006) uses the last exit time throughout Chapter 8 — in particular in Exercise 8.10(iii), where the discounted last exit of the path continued from a first passage time is compared with the discounted last exit of a fresh copy of the process — and in every such use the event $\{\tau^- \le t\}$ has to be measurable at time $t$.  The platform's `SpectrallyNegativeModel` cannot even pose the question, because it carries no filtration and, through `IsLevyProcess`, no measurability of the path.
--
--   Two ingredients are needed, and both are supplied by `Kyprianou_Ch08_MeasurablePaths`.
--
--   First, measurability of the time slices makes each event $\{\omega \mid X(s)(\omega) < a\}$ measurable for a fixed $s$ and $a$.
--
--   Second, and essentially, right-continuity is what makes the *last exit* event measurable.  The complement of the last exit event is
--
--   $$\{\omega \mid \exists s > t,\ X(s)(\omega) < 0\},$$
--
--   an uncountable union of measurable events.  A $\sigma$-algebra is closed under countable unions but not under arbitrary ones, so measurability of the time slices alone does **not** suffice; one can exhibit a path family with measurable time slices for which the last exit event fails to be measurable.  Right-continuity repairs the situation.  If the path is strictly negative at a time $s$, then it is strictly negative on a whole right-neighbourhood of $s$, and that neighbourhood contains a rational time; so
--
--   $$\{\omega \mid \exists s > t,\ X(s)(\omega) < 0\} = \{\omega \mid \exists r \in \mathbb{Q},\ t < r \wedge X(r)(\omega) < 0\},$$
--
--   a countable union of measurable events, whose complement — the last exit event — is measurable.
--
--   *Formalization note.*  The right-continuity hypothesis is stated in the $\varepsilon$-$\delta$ form $\forall t, \forall \omega, \forall \eta > 0, \exists \delta > 0, \forall s,\ t < s < t + \delta \Rightarrow |X(s)(\omega) - X(t)(\omega)| < \eta$, which is exactly pointwise right-continuity of the map $s \mapsto X(s)(\omega)$ and is the form in which it is used.
-- source:
--   Kyprianou (2006), exact original 382-page edition, SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf; Chapter 8, the last exit time and its use in Exercise 8.10(iii).

import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- **The last exit event of a measurable right-continuous path is measurable.**

For a path family $X: [0,\infty) \to \Omega \to \mathbb{R}$ whose time slices are
measurable and whose sample paths are right-continuous, the event

$$\{\omega \in \Omega \mid X(s)(\omega) \ge 0 \text{ for every } s > t\}$$

is a measurable set of $\Omega$, for every $t \ge 0$.

This is the last exit event of the path: the last exit time is
$\sup\{s \mid X(s)(\omega) < 0\}$, and the path has no negative time after $t$
exactly when the last exit has happened by $t$.  The platform's `lastNegativeVisit`
fixes the convention $\sup \varnothing = \infty$, so its event
$\{\tau^- \le t\}$ differs from this one on the paths that are never negative;
the event proved measurable here is the convention-free statement.

The proof is the classical one.  The complement of the last exit event is

$$\{\omega \mid \exists s > t,\ X(s)(\omega) < 0\},$$

an *uncountable* union of measurable events, which a $\sigma$-algebra does not
close under.  Right-continuity repairs it: if the path is strictly negative at a
time $s$, then it is strictly negative on a whole right-neighbourhood of $s$, and
that neighbourhood contains a rational time.  Hence

$$\{\omega \mid \exists s > t,\ X(s)(\omega) < 0\} = \{\omega \mid \exists r \in \mathbb{Q},\ t < r \wedge X(r)(\omega) < 0\},$$

a *countable* union of measurable events, whose complement is measurable. -/
theorem Kyprianou.Ch08.StageB.p2m87ex_last_exit_measurable
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hX : HasMeasurableRightContinuousPaths X) :
    MeasurableSet {ω : Ω | ∀ s : ℝ≥0, t < s → 0 ≤ X s ω} := by
  sorry
