-- Prove2me | Theorems.hex_b8.hex_58.Thm_PriceCapacities_UpperBound_Support_lemma_9_3
-- name    : PriceCapacities.UpperBound.Support.lemma_9_3
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:19:24.781509+00:00
-- url     : https://prove2.me/theorems/b858b179-7fca-59b9-8b7f-acc191ce5907
-- title:
--   Lemma 9.3 — squared radius of modified power-cost error vectors
-- statement:
--   For each integer $z\geq2$ there is a constant $C_z>0$ with the following property. Fix a reference clustering in a pseudometric space, any two realizations of the balanced-pair sampler with budget $T\geq1$, and a modification scale $0<\eta<1/2$. Every normalized error vector $v$ for the modified power costs satisfies $$\sum_s v_s^2\leq C_z.$$ The sum runs over matched sample pairs. The bound is uniform in the number of centers, the input and the sample budget.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Nets.lean#L1913

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem lemma_9_3 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T), 1 ≤ T → 0 < η →
      η < 1 / 2 → ∀ v ∈ A.modErrVecs T η ω ω', ∑ s, v s ^ 2 ≤ Cz := by sorry

end PriceCapacities.UpperBound.Support
