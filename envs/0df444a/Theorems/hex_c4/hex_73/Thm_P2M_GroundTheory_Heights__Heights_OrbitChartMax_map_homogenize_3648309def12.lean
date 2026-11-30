-- Prove2me | Theorems.hex_c4.hex_73.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMax_map_homogenize_3648309def12
-- name    : P2M_GroundTheory_Heights__Heights_OrbitChartMax_map_homogenize_3648309def12
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:21:23.034476+00:00
-- url     : https://prove2.me/theorems/c47314a2-b6e1-4438-b3c0-c3977307bdbf
-- title:
--   P2 M Ground Theory Heights  Heights Orbit Chart Max map homogenize 3648309def12: P2 M Ground Theory Heights  Heights Orbit Chart Max map homogenize 3648309def12
-- statement:
--   The P2 M Ground Theory Heights  Heights Orbit Chart Max map homogenize 3648309def12 construction uses the P2 M Ground Theory Heights  Heights Orbit Chart Max map homogenize 3648309def12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/POrbitChartMax.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/POrbitChartMax.lean#L61-L66

import Mathlib
import Definitions.hex_a7.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitChartMax
import Definitions.hex_7c.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PSubringPrimeMaximal
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_df.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.OrbitChartMax
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_OrbitChartMax_map_homogenize_3648309def12 {R : Type*} [CommRing R] (c : (k : ι) → Fin (n k + 1))
    (φ : MvPolynomial (Coord n) ℤ →+* R) (hφ : ∀ k, φ (X ⟨k, c k⟩) = 1)
    (F : MvPolynomial (Coord n) ℤ) : φ (homogenize c F) = φ F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«OrbitChartMax».«map_homogenize» := P2M_GroundTheory_Heights__Heights_OrbitChartMax_map_homogenize_3648309def12
