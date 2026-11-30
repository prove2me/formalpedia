-- Prove2me | Theorems.hex_56.hex_97.Thm_FoundationsML_ModelSelection_pointwise_separable_of_countable_domain
-- name    : FoundationsML.ModelSelection.pointwise_separable_of_countable_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:53.986892+00:00
-- url     : https://prove2.me/theorems/5697a810-a25a-427b-b2f2-13515050c549
-- title:
--   Classes of functions on a countable domain are pointwise separable
-- statement:
--   Every class of functions on a countable domain is pointwise separable.
--
--   Let $X$ be a countable set and let $H$ be any set of functions $X\to\mathbb R$. Then there is a countable subset $H_0\subseteq H$ such that every $h\in H$ is the pointwise limit of a sequence in $H_0$: there are $q_1,q_2,\ldots\in H_0$ with $q_n(x)\to h(x)$ for every $x\in X$.
--
--   Pointwise separability is the standard measurability condition under which the supremum $\sup_{h\in H}(R(h)-\widehat R_S(h))$ can be computed over a countable subclass, so that the uniform deviation bound of Theorem 3.5 and the SRM guarantee (Theorem 4.2) hold rigorously. This lemma shows that the condition is automatic when the input space is countable. Hence the SRM guarantee holds for arbitrary nested hypothesis classes over a countable (for example finite) input space.
--
--   **Formalization Note.** With pointwise convergence as the topology, $\mathbb R^X$ is second countable and metrizable when $X$ is countable. So $H$ is separable, and closure points are limits of sequences.
-- source:
--   Standard topology (product topology on R^X for countable X is second countable and metrizable); measurability condition for Theorem 3.5 / Theorem 4.2 in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, pp. 33, 66

import Mathlib

namespace FoundationsML.ModelSelection

/-- On a countable domain every class of real-valued functions is pointwise separable: it has a
countable subset whose pointwise sequential closure contains the class. This is the measurability
condition `hsep` of `srm_learning_guarantee_pointwise_separable` (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.2, p. 66), so that theorem applies to
arbitrary hypothesis classes over a countable input space. -/
theorem pointwise_separable_of_countable_domain {X : Type*} [Countable X] (H : Set (X → ℝ)) :
    ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ H ∧
      ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)) := by sorry

end FoundationsML.ModelSelection
