-- Prove2me | Theorems.hex_5e.hex_0a.Thm_Kyprianou_Ch10_Draft_mechanism_psi_pos_of_exists_pos
-- name    : Kyprianou.Ch10.Draft.mechanism_psi_pos_of_exists_pos
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T21:11:20.405183+00:00
-- url     : https://prove2.me/theorems/5e0a9f22-f719-546b-9cbf-07d70e9ae6ea
-- title:
--   Branching mechanism trichotomy: one positive value forces psi > 0 everywhere
-- statement:
--   Let $\psi$ be the branching mechanism of a L\u00e9vy--Khintchine parameter set with zero killing and right slope at $0$ nonnegative. If $\psi(\theta) > 0$ for some $\theta > 0$, then $\psi(\theta) > 0$ for every $\theta > 0$, and the right inverse $\Phi(q) = \inf\{\theta : q \leq \psi(\theta)\}$ is finite for every $q > 0$. This is the trichotomy lemma for the repaired Exercise 10.2(i): it is what the non-degeneracy hypothesis buys, via convexity of $\psi$ and the vanishing of $\psi''$ on any interval where $\psi$ vanishes. The zero mechanism is the only exception, and it is excluded by the hypothesis.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2(i) repair design, section 3 (trichotomy lemma). Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.mechanism_psi_pos_of_exists_pos :
    ∀ (T : Mechanism.Parameters),
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) ∧
      (∀ q : Time, 0 < q → (Progeny.rightInverse (Mechanism.psi T) q) ≠ ⊤) := by
  sorry
