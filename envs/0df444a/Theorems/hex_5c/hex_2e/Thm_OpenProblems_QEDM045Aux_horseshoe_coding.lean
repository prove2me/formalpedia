-- Prove2me | Theorems.hex_5c.hex_2e.Thm_OpenProblems_QEDM045Aux_horseshoe_coding
-- name    : OpenProblems.QEDM045Aux.horseshoe_coding
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:40:27.41672+00:00
-- url     : https://prove2.me/theorems/5c2e2eec-3254-5f3a-8a25-7d21af98848c
-- title:
--   A uniform horseshoe coding for the symmetric ABC flow time-1 map
-- statement:
--   A uniform symbolic coding for the time-1 map of the symmetric ABC flow.
--   There exist $\varepsilon>0$ and a single map $h$ from one-sided binary sequences
--   $s:\mathbb N\to\{0,1\}$ into the fundamental box $[0,2\pi)^3$ such that:
--   1. $h(s)$ lies in the box for every sequence $s$;
--   2. if two sequences differ at some index below $n$, then their images are
--      $\varepsilon$-separated at some integer time $k<n$:
--      $\varepsilon < d(\Phi(k)(h(s)),\Phi(k)(h(s')))$.
--
--   The same map $h$ must work for every prefix length $n$, so this is a uniform,
--   nested version of the finite separated-set formulation of positive topological
--   entropy. It is strictly stronger than asking, separately for each $n$, for
--   $2^n$ separated points with no compatibility across different $n$. Constructing
--   such a coding is the hard geometric part of the positive-entropy question for
--   the equal-amplitude ABC flow; the formulation deliberately does not assert
--   exact shift-equivariance, since the one-sided shift is not injective while a
--   smooth ODE flow is injective at fixed time.
-- source:
--   QED open problem QED-M045, https://floration.github.io/QED/#QED-M045 ; the platform definition OpenProblems.QEDM045.Claim uses Bowen's (n, epsilon)-separated-set characterization of topological entropy. The horseshoe-coding formulation strengthens that finite-cardinality form by requiring a single coding map uniform in n.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045

set_option autoImplicit false

namespace OpenProblems.QEDM045Aux

open OpenProblems.QEDM045

/-- A horseshoe coding for the time-1 map of the ABC flow: a single map from
one-sided binary sequences into the fundamental box, uniform across all prefix
lengths, with uniform prefix separation in the flow metric. -/
theorem horseshoe_coding (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ h : (ℕ → Bool) → R3,
      (∀ s, InBox (h s)) ∧
      (∀ n : ℕ, ∀ s s' : ℕ → Bool, (∃ i < n, s i ≠ s' i) →
        ∃ k < n, ε < torusDist (Φ (k : ℝ) (h s)) (Φ (k : ℝ) (h s'))) := by sorry

end OpenProblems.QEDM045Aux
