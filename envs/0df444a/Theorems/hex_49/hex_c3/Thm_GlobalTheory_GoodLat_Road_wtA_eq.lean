-- Prove2me | Theorems.hex_49.hex_c3.Thm_GlobalTheory_GoodLat_Road_wtA_eq
-- name    : GlobalTheory.GoodLat.Road.wtA_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:08:24.481239+00:00
-- url     : https://prove2.me/theorems/49c3b87f-751d-593d-bf15-992e66536f51
-- title:
--   Road: wt A eq
-- statement:
--   The Road construction uses the wt A eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L113-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L113-L126

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice

theorem GlobalTheory.GoodLat.Road.wtA_eq {D : D7} {j : ℕ} (hj : InR D j) {w : WeightFamilies.Wt D j} (hw : IsKappa D j w) (hn : Even D.R.nV) :
    kappaExp (kapRec D) (kapDef_kapRec D) hn j = wtA w := by sorry
