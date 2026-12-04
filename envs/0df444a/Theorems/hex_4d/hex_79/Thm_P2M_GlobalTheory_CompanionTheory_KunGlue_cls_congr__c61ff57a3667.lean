-- Prove2me | Theorems.hex_4d.hex_79.Thm_P2M_GlobalTheory_CompanionTheory_KunGlue_cls_congr__c61ff57a3667
-- name    : P2M_GlobalTheory_CompanionTheory_KunGlue_cls_congr__c61ff57a3667
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:13:41.921462+00:00
-- url     : https://prove2.me/theorems/4d797ec1-130c-5243-8940-6c176fde453f
-- title:
--   P2 M Global Theory Companion Theory Kun Glue cls congr  c61ff57a3667: P2 M Global Theory Companion Theory Kun Glue cls congr  c61ff57a3667
-- statement:
--   The P2 M Global Theory Companion Theory Kun Glue cls congr  c61ff57a3667 construction uses the P2 M Global Theory Companion Theory Kun Glue cls congr  c61ff57a3667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethIsoProperSmooth.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethIsoProperSmooth.lean#L21-L24

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_78.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethIsoProperSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue
variable {K : Type} [Field K]

theorem P2M_GlobalTheory_CompanionTheory_KunGlue_cls_congr__c61ff57a3667 {R : Type} [CommRing R] {L : Cx.{1} R} {n : ℕ} {x y : L.X n} (e : x = y) (hx : L.d n x = 0)
    (hy : L.d n y = 0) : L.cls x hx = L.cls y hy := by sorry

alias «GlobalTheory».«CompanionTheory».«KunGlue».«cls_congr'» := P2M_GlobalTheory_CompanionTheory_KunGlue_cls_congr__c61ff57a3667
