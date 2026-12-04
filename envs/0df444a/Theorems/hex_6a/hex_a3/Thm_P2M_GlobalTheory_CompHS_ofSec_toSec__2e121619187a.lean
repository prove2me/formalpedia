-- Prove2me | Theorems.hex_6a.hex_a3.Thm_P2M_GlobalTheory_CompHS_ofSec_toSec__2e121619187a
-- name    : P2M_GlobalTheory_CompHS_ofSec_toSec__2e121619187a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:52:09.828482+00:00
-- url     : https://prove2.me/theorems/6aa319ba-2a27-5bf7-990b-986ce841c6be
-- title:
--   P2 M Global Theory Comp HS of Sec to Sec  2e121619187a: P2 M Global Theory Comp HS of Sec to Sec  2e121619187a
-- statement:
--   The P2 M Global Theory Comp HS of Sec to Sec  2e121619187a construction uses the P2 M Global Theory Comp HS of Sec to Sec  2e121619187a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsoOverOfIsOpenImmersion.lean#L239-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsoOverOfIsOpenImmersion.lean#L239-L240

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {P B N : LB Y} {O O' : Y.Opens}

theorem P2M_GlobalTheory_CompHS_ofSec_toSec__2e121619187a (O : Y.Opens) (f : H0 p B ⊤) : ofSec p O (toSec f) = restr le_top f := by sorry

alias «GlobalTheory».«CompHS».«ofSec_toSec'» := P2M_GlobalTheory_CompHS_ofSec_toSec__2e121619187a
