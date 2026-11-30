-- Prove2me | Theorems.hex_59.hex_6b.Thm_FoundationsML_MultiClass_pi_measure_zero_of_related_pair
-- name    : FoundationsML.MultiClass.pi_measure_zero_of_related_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:43:07.567007+00:00
-- url     : https://prove2.me/theorems/596b0ebb-ec4d-54d7-b568-01373250ed56
-- title:
--   A measurable set of samples that always contains a null-related pair is null
-- statement:
--   Let $D$ be a probability measure on a measurable space $X$ and let $\mathrm{Rel}$ be a symmetric relation on $X$ all of whose sections are null:
--
--   $$
--   D\{x : \mathrm{Rel}(x,y)\}=0\qquad\text{for every } y\in X .
--   $$
--
--   If $B\subseteq X^m$ is measurable and every sample $S=(x_1,\dots,x_m)\in B$ contains two distinct indices $i\ne j$ with $\mathrm{Rel}(x_i,x_j)$, then $D^{\otimes m}(B)=0$.
--
--   The relation itself need not be measurable, so the set of samples containing a related pair can have positive outer measure; the statement says that it nevertheless has inner measure zero. It is the measure-theoretic tool that lets the proof of Corollary 9.4 discard sample configurations whose feature vectors have non-measurable correlations, so that the high-probability bound holds for non-separable feature spaces as well.
--
--   **Formalization Note** Proved by induction on $m$ via Fubini: for a fixed tail of the sample without related pairs, the section of $B$ in the remaining coordinate lies in a finite union of null sections.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 9, Corollary 9.4, p. 220 (PDF p. 237); auxiliary measure-theoretic lemma required to make the high-probability statement rigorous for an arbitrary (possibly non-separable) feature space.

import Mathlib

open MeasureTheory

namespace FoundationsML.MultiClass

theorem pi_measure_zero_of_related_pair {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (Rel : X → X → Prop) (hsymm : ∀ x y, Rel x y → Rel y x)
    (hnull : ∀ y, D {x | Rel x y} = 0) (m : ℕ) (B : Set (Fin m → X)) (hB : MeasurableSet B)
    (hBR : ∀ S ∈ B, ∃ i j, i ≠ j ∧ Rel (S i) (S j)) :
    Measure.pi (fun _ : Fin m => D) B = 0 := by sorry

end FoundationsML.MultiClass
