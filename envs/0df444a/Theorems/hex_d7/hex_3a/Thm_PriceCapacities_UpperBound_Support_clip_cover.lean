-- Prove2me | Theorems.hex_d7.hex_3a.Thm_PriceCapacities_UpperBound_Support_clip_cover
-- name    : PriceCapacities.UpperBound.Support.clip_cover
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:32:30.554111+00:00
-- url     : https://prove2.me/theorems/d73ab0bf-16c7-4af5-a1e2-536c78a6795e
-- title:
--   Section 9 — covering clipped power-cost error vectors
-- statement:
--   Fix integer $z\geq2$. Suppose the single-center distances on each finite test set $S$ admit nonnegative approximants with additive threshold and relative error $\rho$, with logarithmic family size at most $D\log(2(|S|+1)/\rho)$, for $D\geq1$ and $0<\rho<1/2$. For any reference clustering and two samples of budget $T\geq1$, let the clipping parameter satisfy $0<\eta<1/2$. At each scale $0<\alpha\leq1$ the clipped error vectors have a Euclidean $\alpha$-net $N$ satisfying $$\log |N|\leq C_zDk\log(2+(T+k)k/(\alpha\eta)).$$ This transfers single-center estimates to the coreset sampler for powers.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Clipped.lean#L736

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem clip_cover (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (Qd : ℝ), 1 ≤ Qd →
      (∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → ∃ 𝓑 : Finset (X → ℝ),
        (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧ Real.log 𝓑.card ≤ Qd * Real.log (2 * (S.card + 1) / ρ) ∧
        ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
          dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c) →
      ∀ (T η : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α → α ≤ 1 → 0 < η → η < 1 / 2 →
      ∃ 𝒩, IsNet (A.gVecs T η (A.clipMat η) ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ Cc * Qd * k * plog ((T + k) * k / (α * η)) := by sorry

end PriceCapacities.UpperBound.Support
