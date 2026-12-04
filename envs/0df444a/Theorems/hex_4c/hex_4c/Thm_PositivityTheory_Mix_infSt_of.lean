-- Prove2me | Theorems.hex_4c.hex_4c.Thm_PositivityTheory_Mix_infSt_of
-- name    : PositivityTheory.Mix.infSt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:33.857654+00:00
-- url     : https://prove2.me/theorems/4c4c0350-3027-5d9b-bd90-3a994260850c
-- title:
--   Mix: inf St of
-- statement:
--   The Mix construction uses the inf St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/TraceNondeg.lean#L90-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/TraceNondeg.lean#L90-L112

import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_b2.hex_a0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_TraceNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open mixedEmbedding
open scoped Classical
open Inf

theorem PositivityTheory.Mix.infSt_of (h : RealSt) : InfSt := by sorry
