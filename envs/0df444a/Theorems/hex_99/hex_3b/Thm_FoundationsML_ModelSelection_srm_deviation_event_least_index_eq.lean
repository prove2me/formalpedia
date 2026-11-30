-- Prove2me | Theorems.hex_99.hex_3b.Thm_FoundationsML_ModelSelection_srm_deviation_event_least_index_eq
-- name    : FoundationsML.ModelSelection.srm_deviation_event_least_index_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:58:23.125596+00:00
-- url     : https://prove2.me/theorems/993b6cc6-d564-470c-ab07-12fc5370e430
-- title:
--   SRM proof, (4.5): $\{\sup_{h}R(h)-F_{k(h)}(h)>\epsilon\}=\{\sup_k\sup_{h\in H_k}R(h)-F_k(h)>\epsilon\}$
-- statement:
--   The first equality in (4.5): the SRM deviation event can be indexed by classes instead of by least indices.
--
--   Let $(H_k)_{k\ge1}$ be nested sets of $\{-1,+1\}$-valued hypotheses, $H_k\subseteq H_{k+1}$, with $H=\bigcup_{k\ge1}H_k$. Assume the empirical Rademacher complexity of each $H_k$ is a measurable function of the sample, so that $\mathfrak R_m(H_k)$ is well defined. For a sample $S$ of size $m$, let
--   $$F_k(h)=\widehat R_S(h)+\mathfrak R_m(H_k)+\sqrt{\frac{\log k}{m}},$$
--   and let $k(h)$ be the least index $k\ge1$ with $h\in H_k$. Then for every $\epsilon\in\mathbb R$, the following two events on samples coincide:
--
--   1. there is $h\in H$ with $R(h)-F_{k(h)}(h)>\epsilon$;
--   2. there are $k\ge1$ and $h\in H_k$ with $R(h)-F_k(h)>\epsilon$.
--
--   In supremum notation, $\{\sup_{h\in H}R(h)-F_{k(h)}(h)>\epsilon\}=\{\sup_{k\ge1}\sup_{h\in H_k}R(h)-F_k(h)>\epsilon\}$. This is the first equality in (4.5) of the proof of Theorem 4.2, which turns the event into a countable union over $k$ to which the union bound applies.
--
--   **Formalization Note** A supremum exceeding $\epsilon$ is expressed as the existence of a witness exceeding $\epsilon$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, proof of Theorem 4.2, first equality of (4.5) (p. 66); definition of k(h) (p. 65)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The first equality of (4.5) in the proof of Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 66), as an identity of events for nested
binary classes: `sup_{h∈H} R(h) − F_{k(h)}(h) > ε` iff `sup_{k≥1} sup_{h∈H_k} R(h) − F_k(h) > ε`,
where `F_k(h) = R̂_S(h) + R_m(H_k) + sqrt(log k / m)` and `k(h)` is the least index with
`h ∈ H_k`. -/
theorem srm_deviation_event_least_index_eq {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (ε : ℝ) :
    {S : Fin m → X | ∃ h, (∃ k, 1 ≤ k ∧ h ∈ Hk k) ∧
        ε < GeneralizationError D c h - (EmpiricalError S c h +
          RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m))} =
      {S : Fin m → X | ∃ k, 1 ≤ k ∧ ∃ h ∈ Hk k,
        ε < GeneralizationError D c h - (EmpiricalError S c h +
          RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))} := by sorry

end FoundationsML.ModelSelection
