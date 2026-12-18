-- Prove2me | Theorems.hex_bc.hex_94.Thm_GlobalTheory_PD_XCover_Overlap_germ_awayToSection_mul
-- name    : GlobalTheory.PD.XCover.Overlap.germ_awayToSection_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:09:48.947487+00:00
-- url     : https://prove2.me/theorems/bc94c6f3-da2e-59d1-9a35-95792959d808
-- title:
--   Overlap: germ away To Section mul
-- statement:
--   The Overlap construction uses the germ away To Section mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PulledBackProjCoordinateRatioOverlapDiv.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PulledBackProjCoordinateRatioOverlapDiv.lean#L25-L40

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
import Definitions.hex_93.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PulledBackProjCoordinateRatioOverlapDiv
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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

theorem GlobalTheory.PD.XCover.Overlap.germ_awayToSection_mul (a b : Fin (d + 1)) {x : MvPolynomial (Fin (d + 1)) ℂ} (hx : x = X a * X b)
    (y : PSpace ℂ d) (hya : y ∈ chart d a)
    (hy : y ∈ Proj.basicOpen (homogeneousSubmodule (Fin (d + 1)) ℂ) x)
    (s : Away (homogeneousSubmodule (Fin (d + 1)) ℂ) (X a)) :
    (PSpace ℂ d).presheaf.germ (chart d a) y hya
        (Proj.awayToSection (homogeneousSubmodule (Fin (d + 1)) ℂ) (X a) s) =
      (PSpace ℂ d).presheaf.germ _ y hy (Proj.awayToSection (homogeneousSubmodule (Fin (d + 1)) ℂ) x
        (HomogeneousLocalization.awayMap (homogeneousSubmodule (Fin (d + 1)) ℂ) (X_mem_one d b) hx s)) := by sorry
