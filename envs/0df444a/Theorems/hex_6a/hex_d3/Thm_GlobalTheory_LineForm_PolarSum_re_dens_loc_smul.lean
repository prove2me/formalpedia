-- Prove2me | Theorems.hex_6a.hex_d3.Thm_GlobalTheory_LineForm_PolarSum_re_dens_loc_smul
-- name    : GlobalTheory.LineForm.PolarSum.re_dens_loc_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:37:49.337822+00:00
-- url     : https://prove2.me/theorems/6ad3a87d-b5d1-5b54-9a11-c35a10d35d61
-- title:
--   Polar Sum: re dens loc smul
-- statement:
--   The Polar Sum construction uses the re dens loc smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralChernCombination.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedIntegralChernCombination.lean#L35-L42

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_a4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithVarComplexPointsCompact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralChernCombination
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolarSum
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.LineForm.PolarSum.re_dens_loc_smul (t : ℝ) (α : A.Fld) (i : A.ι) (v : ReciprocityTheory.L2DbarEstimates.V n) :
    (dens (A.loc ((t : ℂ) • α) i v)).re = t * (dens (A.loc α i v)).re := by sorry
