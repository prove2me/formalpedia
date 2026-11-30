-- Prove2me | Theorems.hex_b6.hex_ff.Thm_BramsonQueueing_Instability_no_simultaneous_completions
-- name    : BramsonQueueing.Instability.no_simultaneous_completions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:08.25573+00:00
-- url     : https://prove2.me/theorems/b6ff39c7-47f1-4557-9b32-b72d1bfbb99c
-- title:
--   No two classes complete service simultaneously (a.s.)
-- statement:
--   **No simultaneous service completions in the random Lu–Kumar network.**
--
--   Consider the random Lu–Kumar network of Bramson, Section 3.1: four classes on the route $1\to2\to3\to4\to\text{exit}$, station 1 serving classes 1 and 4 and station 2 serving classes 2 and 3 under preemptive-resume priority (class 4 over class 1, class 2 over class 3), rate-one Poisson arrivals and mutually independent exponential service requirements with means $m_k>0$, independent of the arrivals. Let $C_k(t)$ be the number of service completions at class $k$ during $(0,t]$, for a run started from an arbitrary finite queue vector $z_0$.
--
--   Say that class $k$ *completes a service at time* $t>0$ if $C_k(s)<C_k(t)$ for every $s\in[0,t)$, i.e. the left limit $C_k(t-)$ is strictly smaller than $C_k(t)$. Then, almost surely, for every pair of distinct classes $k\neq l$ and every $t>0$,
--
--   $$
--   \neg\bigl(C_k(t-)<C_k(t)\ \text{ and }\ C_l(t-)<C_l(t)\bigr).
--   $$
--
--   In words: with probability one, no two distinct classes ever complete service at exactly the same instant, at any (random) real time.
--
--   This is the probability-zero fact implicit in the phrase "a.s." in Bramson's observation (3.6) and Lemma 3.3: once one of the high-priority classes 2 and 4 is empty, both can become occupied again only if a class-1 and a class-3 service end at the same instant. For two classes at the same station this is excluded pathwise by the priority rule. For two classes at different stations it is a genuinely probabilistic statement about the continuous service laws.
--
--   **Formalization Note.** Lean indexes classes $0,1,2,3$ for the book's $1,2,3,4$. A completion jump of $C_k$ at $t$ is expressed as `∀ s ∈ Set.Ico 0 t, C k s ω < C k t ω`.
-- source:
--   Maury Bramson, Stability of Queueing Networks, LNM 1950 (Springer 2008), Section 3.1, printed p. 57: the 'a.s.' in (3.6) and Lemma 3.3 (random Lu-Kumar network)

import Mathlib
import Definitions.hex_90.hex_f2.Def_BramsonQueueing_Instability_LuKumarRun

namespace BramsonQueueing.Instability

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Almost surely, two distinct classes never complete service at the same instant:
there is no time `t > 0` at which both completion counts jump, a jump of `C k` at `t`
meaning `C k s < C k t` for every `s ∈ [0, t)`. -/
theorem no_simultaneous_completions {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ} (r : LuKumarRun p z₀) :
    ∀ᵐ ω, ∀ k l : Fin 4, k ≠ l → ∀ t : ℝ, 0 < t →
      ¬ ((∀ s ∈ Set.Ico (0 : ℝ) t, r.C k s ω < r.C k t ω) ∧
         (∀ s ∈ Set.Ico (0 : ℝ) t, r.C l s ω < r.C l t ω)) := by sorry

end BramsonQueueing.Instability
