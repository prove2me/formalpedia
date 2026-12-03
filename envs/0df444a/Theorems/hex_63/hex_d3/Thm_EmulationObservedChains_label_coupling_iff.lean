-- Prove2me | Theorems.hex_63.hex_d3.Thm_EmulationObservedChains_label_coupling_iff
-- name    : EmulationObservedChains.label_coupling_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:14:07.290538+00:00
-- url     : https://prove2.me/theorems/63d30ebb-5307-5ae7-b0f7-ae5d7927768d
-- title:
--   Coupling the original finite state laws with a prescribed error in their observed labels
-- statement:
--   Fix a labelling of a finite set and two probability mass functions $p,q$ on its original states. For $0≤ε≤1$, prove that there exists a nonnegative joint table with these precise original-state marginals and probability at most $ε$ of distinct labels if and only if the sum of the absolute differences of the label masses is at most $2ε$. Several states may share one label, and some labels may have empty preimage.
-- source:
--   Finite labelled-state exercise using the maximal-coupling identity for discrete laws in I. Sason, Entropy Bounds for Discrete Random Variables via Maximal Coupling (2013), Section II, https://doi.org/10.1109/TIT.2013.2274515 . The additional lifting requirement is to preserve both original state marginals while optimizing disagreement only at the label level.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationObservedChains
theorem label_coupling_iff (n k : Nat) (label : Fin n → Fin k)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∃ w : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, (∑ j, w i j) = p i) ∧ (∀ j, (∑ i, w i j) = q j) ∧
      (∑ i, ∑ j, if label i = label j then 0 else w i j) ≤ ε) ↔
    (∑ c : Fin k, |(∑ i, if label i = c then p i else 0) -
                     (∑ j, if label j = c then q j else 0)|) ≤ 2 * ε := by sorry
end EmulationObservedChains
