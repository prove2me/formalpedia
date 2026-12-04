-- Prove2me | Theorems.hex_73.hex_3f.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_goodInv_prod
-- name    : PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:22:22.719256+00:00
-- url     : https://prove2.me/theorems/733fd7f8-47f1-5118-8cd2-3daf145efb9f
-- title:
--   Good Inverse Dense Range: good Inv prod
-- statement:
--   The Good Inverse Dense Range construction uses the good Inv prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L40-L57

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange

theorem PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_prod {A C : Type} [CommRing A] [TopologicalSpace A] [CommRing C] [TopologicalSpace C]
    (hA : GoodInv A) (hC : GoodInv C) : GoodInv (A × C) := by sorry
