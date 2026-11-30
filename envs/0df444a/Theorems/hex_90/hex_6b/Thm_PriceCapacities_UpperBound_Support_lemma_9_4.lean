-- Prove2me | Theorems.hex_90.hex_6b.Thm_PriceCapacities_UpperBound_Support_lemma_9_4
-- name    : PriceCapacities.UpperBound.Support.lemma_9_4
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:32:59.237904+00:00
-- url     : https://prove2.me/theorems/906bf2cd-b6a3-4578-bfba-7a504413dc84
-- title:
--   Lemma 9.4 — Euclidean covering bound for modified power costs
-- statement:
--   For integer $z\geq2$, take a Euclidean reference clustering with $k\geq1$ centers and two sampled realizations of budget $T\geq1$. At scales $0<\alpha\leq1$ and $0<\eta<1/2$, the normalized modified power-cost error vectors have an $\alpha$-net $N$ with $$\log |N|\leq C_z(k^2+k\alpha^{-2})\log^{C_z}(2+(T+k)k/(\alpha\eta)).$$ The bound is independent of the ambient Euclidean dimension.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Nets.lean#L3627

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem lemma_9_4 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)) (αref : ℝ)
      (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α → α ≤ 1 →
      0 < η → η < 1 / 2 →
      ∃ 𝒩, IsNet (A.modErrVecs T η ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ Cz * (k ^ 2 + k * α⁻¹ ^ 2) * plog ((T + k) * k / (α * η)) ^ Cz := by sorry

end PriceCapacities.UpperBound.Support
