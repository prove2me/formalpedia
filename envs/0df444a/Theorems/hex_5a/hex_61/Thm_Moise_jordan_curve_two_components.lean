-- Prove2me | Theorems.hex_5a.hex_61.Thm_Moise_jordan_curve_two_components
-- name    : Moise.jordan_curve_two_components
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T14:18:25.345619+00:00
-- url     : https://prove2.me/theorems/5a61359e-39de-5c2a-ba5d-b87156b8ca5e
-- title:
--   Jordan curve theorem (separation)
-- statement:
--   For a simple closed curve J in the plane, the complement has exactly two connected components, one bounded and one unbounded, and J is the frontier of each.
-- source:
--   child lemma of Moise.jordan_curve_isTame

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7a.hex_b5.Def_Moise_Tame2D
namespace Moise

theorem jordan_curve_two_components
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      (Set.range γ)ᶜ = U ∪ V ∧ frontier U = Set.range γ ∧ frontier V = Set.range γ := by sorry
