-- Prove2me | Theorems.hex_4a.hex_ee.Thm_GlobalTheory_ValConstOfPowEq_pull_g
-- name    : GlobalTheory.ValConstOfPowEq.pull_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:21:30.509381+00:00
-- url     : https://prove2.me/theorems/4aee67c5-fddd-5133-b110-db5b13849d79
-- title:
--   Val Const Of Pow Eq: pull g
-- statement:
--   The Val Const Of Pow Eq construction uses the pull g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L48-L52

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.ValConstOfPowEq.pull_g (L : LB X) (q : Y ⟶ X) (i j : PUnit → L.ι) :
    (L.pull q).g i j = res (le_inf (inf_le_left.trans (LB.wchart_le L (fun _ => q) i PUnit.unit))
      (inf_le_right.trans (LB.wchart_le L (fun _ => q) j PUnit.unit)))
      (pullU q _ (L.g (i PUnit.unit) (j PUnit.unit))) := by sorry
