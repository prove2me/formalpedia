-- Prove2me | Theorems.hex_4e.hex_d3.Thm_Kyprianou_Ch10_Bridges_reflected_triplet_matches_chapter_ten_mechanism
-- name    : Kyprianou.Ch10.Bridges.reflected_triplet_matches_chapter_ten_mechanism
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:10:21.879755+00:00
-- url     : https://prove2.me/theorems/4ed3b046-c538-50a1-8e62-a9a959ba93c3
-- title:
--   The reflected Lévy triplet has the Chapter 10 mechanism as exponent
-- statement:
--   Reflect the positive jump measure and its truncation, take the square root of the Gaussian variance, and reverse the drift sign. The canonical spectrally negative exponent then equals the original branching mechanism.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.reflected_triplet_matches_chapter_ten_mechanism (T : Mechanism.Parameters) (hk : T.killing = 0) :
    let ν := T.jumps.map (fun z : Time => -(z : ℝ))
    ν (Ici 0) = 0 ∧
    (∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) < ⊤ ∧
    ∀ θ : Time, AvramDividend.Classical.laplaceExponent
      (-T.drift) (Real.sqrt (T.gaussianVariance : ℝ)) ν (θ : ℝ) = Mechanism.psi T θ := by sorry
