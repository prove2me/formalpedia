-- Prove2me | Theorems.hex_a9.hex_35.Thm_P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_continuous__S_0141823caa60
-- name    : P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_continuous__S_0141823caa60
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:22.896968+00:00
-- url     : https://prove2.me/theorems/a935bfdc-1d3b-500c-a5e4-b188cab933ee
-- title:
--   P2 M Positivity Theory jump Windows Good Inverse Dense Range continuous  S 0141823caa60: P2 M Positivity Theory jump Windows Good Inverse Dense Range continuous  S 0141823caa60
-- statement:
--   The P2 M Positivity Theory jump Windows Good Inverse Dense Range continuous  S 0141823caa60 construction uses the P2 M Positivity Theory jump Windows Good Inverse Dense Range continuous  S 0141823caa60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L233-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L233-L234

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_continuous__S_0141823caa60 (S : Finset (Pl E)) : Continuous (σS S) := by sorry

alias «PositivityTheory».«jumpWindows».«GoodInverseDenseRange».«continuous_σS» := P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_continuous__S_0141823caa60
