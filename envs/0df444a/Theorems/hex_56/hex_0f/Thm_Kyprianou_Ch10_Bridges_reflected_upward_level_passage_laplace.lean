-- Prove2me | Theorems.hex_56.hex_0f.Thm_Kyprianou_Ch10_Bridges_reflected_upward_level_passage_laplace
-- name    : Kyprianou.Ch10.Bridges.reflected_upward_level_passage_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:35:48.670105+00:00
-- url     : https://prove2.me/theorems/560fc1f7-e975-5c1d-accc-d1d39882c5ab
-- title:
--   The reflected original-law process has the upward transform at every nonnegative level
-- statement:
--   Apply the verified Chapter 3 theorem on the same original probability law. The level is arbitrary and stays independent of the initial law used to construct the reflected process.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Bridges.reflected_upward_level_passage_laplace {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (hψ : ∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ)
    (q z : Time) (hq : 0 < q) :
    (∫⁻ w, expNegMass q (show Mass from Kyprianou.Ch03.firstHittingTime L.X (Ioi (z : ℝ)) w) ∂P) =
      expNegMass (Progeny.rightInverse (Mechanism.psi T) q).toNNReal (z : Mass) := by sorry
