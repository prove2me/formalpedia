-- Prove2me | Theorems.hex_8d.hex_24.Thm_Kyprianou_Ch07_Bridges_finiteMeanPartsIntegrableAndMean
-- name    : Kyprianou.Ch07.Bridges.finiteMeanPartsIntegrableAndMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:26:26.130694+00:00
-- url     : https://prove2.me/theorems/8d249029-e1bf-5ed9-898d-5ffb75ce5908
-- title:
--   Finite positive and negative mean parts give integrability and the signed mean
-- statement:
--   Split the absolute value into the positive and negative parts. Finite extended integrals give integrability; the ordinary signed integral is their real-valued difference.
-- source:
--   Kyprianou (2006), Theorem 7.2; valid mean branches and small-jump obstruction.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.finiteMeanPartsIntegrableAndMean {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (X : NNReal → Omega → Real) (hm : Measurable (X 1))
    (hp : Kyprianou.Ch07.positiveMeanPart P X < ⊤)
    (hn : Kyprianou.Ch07.negativeMeanPart P X < ⊤) :
    Integrable (fun w => |X 1 w|) P ∧
    (∫ w, X 1 w ∂P) =
      (Kyprianou.Ch07.positiveMeanPart P X).toReal -
      (Kyprianou.Ch07.negativeMeanPart P X).toReal := by
  sorry
