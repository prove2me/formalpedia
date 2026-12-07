-- Prove2me | Theorems.hex_c4.hex_8b.Thm_Kyprianou_Ch10_Bridges_actual_reflected_levy_model
-- name    : Kyprianou.Ch10.Bridges.actual_reflected_levy_model
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:17:25.695817+00:00
-- url     : https://prove2.me/theorems/c48b2660-301e-5fee-a13a-55e428304f0d
-- title:
--   The original law carries the reflected spectrally negative Lévy model
-- statement:
--   Construct the reflected zero-start process on the same law and natural filtration. Verify the true transformed triplet, path regularity, stationary independent increments and original Laplace transforms.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.actual_reflected_levy_model {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (x : ℝ) :
    ∃ (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy (X.law x) F),
      (∀ t, F t = levyNaturalPast X t) ∧
      (∀ t w, L.X t w = X.path 0 w - X.path t w) ∧
      (∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ) := by sorry
