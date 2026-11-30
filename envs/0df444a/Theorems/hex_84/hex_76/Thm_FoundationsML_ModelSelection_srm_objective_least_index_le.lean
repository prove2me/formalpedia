-- Prove2me | Theorems.hex_84.hex_76.Thm_FoundationsML_ModelSelection_srm_objective_least_index_le
-- name    : FoundationsML.ModelSelection.srm_objective_least_index_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:57:01.225203+00:00
-- url     : https://prove2.me/theorems/84764d5e-d0fc-4e5a-9aa0-08a4a7cbd412
-- title:
--   SRM objective of $h$ is minimized at its least index $k(h)$
-- statement:
--   The SRM objective of a hypothesis is smallest at its least index.
--
--   Let $D$ be a probability distribution on a measurable space $X$, let $c$ be a target, and let $(H_k)_{k\ge1}$ be a nested family ($H_k\subseteq H_{k+1}$) of sets of $\{-1,+1\}$-valued hypotheses whose empirical Rademacher complexities $S\mapsto\widehat{\mathfrak R}_S(H_k)$ are measurable. For a sample $S$ of size $m$ define the SRM objective
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}}.$$
--   If $k\ge1$ and $h\in H_k$, then
--   $$F_{k(h)}(h)\le F_k(h),$$
--   where $k(h)$ is the least index with $h\in H_k$.
--
--   This is why SRM (Section 4.3) can be phrased as minimizing $\widehat R_S(h)+\mathfrak R_m(H_{k(h)})+\sqrt{\log k(h)/m}$ over the union $H=\bigcup_kH_k$. For a fixed $h$, larger classes only increase both the complexity term and the $\sqrt{\log k/m}$ term. In particular, an SRM solution that minimizes $F_k(h)$ over all pairs $(k,h)$ may be taken to be evaluated at $k(h)$.
--
--   **Formalization Note.** The measurability assumption is the hypothesis `hHk_sup` of the SRM statements; it is needed for the monotonicity $\mathfrak R_m(H_{k(h)})\le\mathfrak R_m(H_k)$ of the Bochner integrals.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, p. 66 (definition of the SRM solution and of k(h))

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- For nested binary classes with measurable empirical complexity, the SRM objective of a fixed
hypothesis `h` is minimized at its least index (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.3, p. 66):
`F_{k(h)}(h) ≤ F_k(h)` whenever `k ≥ 1` and `h ∈ H_k`, where
`F_k(h) = R̂_S(h) + R_m(H_k) + sqrt(log k / m)`. -/
theorem srm_objective_least_index_le {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (S : Fin m → X) (h : X → ℝ) (k : ℕ) (hk : 1 ≤ k) (hh : h ∈ Hk k) :
    EmpiricalError S c h + RademacherComplexity D (Hk (LeastIndex Hk h)) m +
        Real.sqrt (Real.log (LeastIndex Hk h) / m) ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m) := by sorry

end FoundationsML.ModelSelection
