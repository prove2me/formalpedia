-- Prove2me | Theorems.hex_9d.hex_27.Thm_Mata2024_Bridges_signedPayoffChordFromL1Gap
-- name    : Mata2024.Bridges.signedPayoffChordFromL1Gap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:17.503517+00:00
-- url     : https://prove2.me/theorems/9d27a361-80c4-58c0-bad8-003fac748bb3
-- title:
--   SignedPayoffChordFromL1Gap
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.signedPayoffChordFromL1Gap {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w : ℝ→ℝ) (hw : Measurable w) (C : ℝ) (hC : 0≤C)
    (hL : ∀ x y, |w x-w y| ≤ C*|x-y|)
    (B : A→ℝ) (hmB : Measurable B) (s : A→ℝ)
    (k : ℝ) (hk : |k|=1)
    (m : A→ℝ) (hm : Measurable m) (hM : ∀ a,m a=0 ∨ m a=1)
    (hs : ∀ᵐ a ∂μ,m a=1 → Tendsto (fun ε : ℝ => (w (B a+k*ε)-w (B a))/(k*ε))
      (𝓝[>]0) (𝓝 (s a)))
    (d : ℝ→A→ℝ) (hmd : ∀ ε,Measurable (d ε))
    (hD : ∀ᶠ ε : ℝ in 𝓝[>]0,∀ᵐ a ∂μ,d ε a∈Icc (0:ℝ) 1)
    (hL1 : Tendsto (fun ε : ℝ => ∫ a, |d ε a-m a| ∂μ) (𝓝[>]0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ a,(w (B a+k*ε*d ε a)-w (B a))/(k*ε) ∂μ) (𝓝[>]0)
      (𝓝 (∫ a,m a*s a ∂μ)) := by sorry
