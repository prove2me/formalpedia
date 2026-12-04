-- Prove2me | Theorems.hex_79.hex_85.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_goodInv_pi
-- name    : PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:22:16.162121+00:00
-- url     : https://prove2.me/theorems/79858e4b-a3f9-55c3-84c7-bfc729d823ce
-- title:
--   Good Inverse Dense Range: good Inv pi
-- statement:
--   The Good Inverse Dense Range construction uses the good Inv pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L22-L38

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

theorem PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_pi {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, CommRing (K i)] [∀ i, TopologicalSpace (K i)]
    (h : ∀ i, GoodInv (K i)) : GoodInv (∀ i, K i) := by sorry
