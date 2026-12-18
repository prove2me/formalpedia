-- Prove2me | Theorems.hex_da.hex_bd.Thm_GlobalTheory_PD_XCover_Overlap_awayRatio_change
-- name    : GlobalTheory.PD.XCover.Overlap.awayRatio_change
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:07:22.578287+00:00
-- url     : https://prove2.me/theorems/dabd523b-b429-5f17-88ed-91d53879b178
-- title:
--   Overlap: away Ratio change
-- statement:
--   The Overlap construction uses the away Ratio change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PulledBackProjCoordinateRatioOverlapDiv.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PulledBackProjCoordinateRatioOverlapDiv.lean#L55-L67

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_93.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledBackProjCoordinateRatioOverlapDiv
import Theorems.hex_9f.hex_59.Thm_GlobalTheory_CxForm_HolAtlas_IsDeg_mul_comm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
open MvPolynomial HomogeneousLocalization
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.XCover
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory.PD.XCover.Overlap
variable {d : ℕ}

theorem GlobalTheory.PD.XCover.Overlap.awayRatio_change (a i j : Fin (d + 1)) :
    HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (d + 1)) ℂ) (X_mem_one d a)
        (mul_comm (X a) (X i)) (awayRatio i j) =
      HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (d + 1)) ℂ) (X_mem_one d i)
          (rfl : X a * X i = X a * X i) (awayRatio a j) *
        HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (d + 1)) ℂ) (X_mem_one d a)
          (mul_comm (X a) (X i)) (awayRatio i a) := by sorry
