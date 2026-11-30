-- Prove2me | Theorems.hex_58.hex_fa.Thm_LowRandomnessDP_KNorm_Aux_periodic_volume
-- name    : LowRandomnessDP.KNorm.Aux.periodic_volume
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:50.367588+00:00
-- url     : https://prove2.me/theorems/58fa433b-5db4-46dc-9639-97c9251bc27b
-- title:
--   Wrapping a set onto the fundamental cube of $L\mathbb Z^d$ does not increase volume
-- statement:
--   Let $L>0$, let $Q=[0,L)^d$ be the fundamental cube of the lattice $L\mathbb Z^d$, and let $A\subseteq\mathbb R^d$ be measurable. Consider the set of points of the cube that some lattice translate carries into $A$,
--   $$
--   W(A)=\{u\in Q:\ u+Lz\in A\text{ for some }z\in\mathbb Z^d\}.
--   $$
--   Then
--
--   1. $\operatorname{vol}(W(A))\le\operatorname{vol}(A)$;
--   2. if the lattice translates of $A$ are pairwise disjoint, i.e. $a\in A$, $z\in\mathbb Z^d$ and $a+Lz\in A$ force $z=0$, then $\operatorname{vol}(W(A))=\operatorname{vol}(A)$.
--
--   In the language of the source, $W(A)$ is the image of $A$ in the flat torus $\mathbb R^d/L\mathbb Z^d$, and the statement computes the probability that a uniform point of the torus lands in a ball $q+rK$, which is $\operatorname{vol}(rK)/\operatorname{vol}(T)$ when $L$ exceeds the diameter of $rK$.
-- source:
--   Ghentiyala–Kamath–Kumar–Manurangsi, Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries, STOC 2027 submission #514, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf, §3.1 proof of Lemma 3.1 (PDF p. 9–10): volume of the flat torus R^d/(L Z^d) hit by a translate of a body

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LowRandomnessDP.KNorm.Aux

theorem periodic_volume (d : ℕ) (L : ℝ) (hL : 0 < L)
    (A : Set (Vec d)) (hA : MeasurableSet A) :
    volume {u : Vec d | (∀ i, 0 ≤ u i ∧ u i < L) ∧
        ∃ z : Fin d → ℤ, u + L • (fun i => (z i : ℝ)) ∈ A} ≤ volume A ∧
    ((∀ a ∈ A, ∀ z : Fin d → ℤ, a + L • (fun i => (z i : ℝ)) ∈ A → z = 0) →
      volume {u : Vec d | (∀ i, 0 ≤ u i ∧ u i < L) ∧
        ∃ z : Fin d → ℤ, u + L • (fun i => (z i : ℝ)) ∈ A} = volume A) := by sorry

end LowRandomnessDP.KNorm.Aux
