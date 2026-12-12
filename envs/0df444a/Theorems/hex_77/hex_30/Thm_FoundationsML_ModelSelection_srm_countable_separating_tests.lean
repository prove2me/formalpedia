-- Prove2me | Theorems.hex_77.hex_30.Thm_FoundationsML_ModelSelection_srm_countable_separating_tests
-- name    : FoundationsML.ModelSelection.srm_countable_separating_tests
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T02:19:11.296238+00:00
-- url     : https://prove2.me/theorems/773071a7-f83a-5499-9924-8874dc429940
-- title:
--   Countably many measurable tests suffice to separate inputs for all binary classifiers with measurable empirical Rademacher complexity
-- statement:
--   Let $H_k$, $k\ge 1$, be any countable family of classes of measurable maps $X\to\{-1,1\}$. For some fixed $m\ge 2$, assume each empirical Rademacher complexity $\widehat{\mathfrak R}_S(H_k)$ is measurable on the product space $X^m$. Then there is a countable family $\mathcal C$ of measurable subsets of $X$ such that
--   $$
--   (\forall A\in\mathcal C,\ x\in A\iff y\in A)
--   \quad\Longrightarrow\quad
--   (\forall k\ge1,\ \forall h\in H_k,\ h(x)=h(y)).
--   $$
--
--   The tests are common to all classes, including uncountable ones. They need only separate inputs on which some hypothesis differs. This is a consequence of the empirical complexity measurability hypothesis used in structural risk minimization. It need not give pointwise separability of the hypothesis classes.
-- source:
--   Auxiliary result on the measurability assumptions of FoundationsML.ModelSelection.srm_learning_guarantee_v2. Uses Definition 3.1 of Mohri, Rostamizadeh and Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press, 2018, p. 30.

import Mathlib
import Definitions.hex_72.hex_00.Def_FoundationsML_ModelSelection_EmpiricalRademacherComplexity_v2

open MeasureTheory
open FoundationsML.ModelSelection Set Classical

theorem FoundationsML.ModelSelection.srm_countable_separating_tests {X : Type*} [MeasurableSpace X] {m : ℕ} (hm : 2 ≤ m)
    {Hk : ℕ → Set (X → ℝ)} (hb : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hM : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hR : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S)) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ x y : X, (∀ s ∈ C, x ∈ s ↔ y ∈ s) → ∀ k, 1 ≤ k → ∀ h ∈ Hk k, h x = h y := by sorry
