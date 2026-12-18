-- Prove2me | Theorems.hex_92.hex_8d.Thm_GlobalTheory_PD_XCover_Overlap_ratioSec_eq
-- name    : GlobalTheory.PD.XCover.Overlap.ratioSec_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:07:59.506132+00:00
-- url     : https://prove2.me/theorems/928df4ce-1375-5bbf-8507-fd988c9520ac
-- title:
--   Overlap: ratio Sec eq
-- statement:
--   The Overlap construction uses the ratio Sec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PulledBackProjCoordinateRatioOverlapDiv.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PulledBackProjCoordinateRatioOverlapDiv.lean#L22-L23

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_93.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledBackProjCoordinateRatioOverlapDiv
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

theorem GlobalTheory.PD.XCover.Overlap.ratioSec_eq (i j : Fin (d + 1)) :
    ratioSec d i j = Proj.awayToSection (homogeneousSubmodule (Fin (d + 1)) ℂ) (X i) (awayRatio i j) := by sorry
