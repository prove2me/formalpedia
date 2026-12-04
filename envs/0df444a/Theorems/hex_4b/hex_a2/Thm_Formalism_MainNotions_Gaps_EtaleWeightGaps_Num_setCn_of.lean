-- Prove2me | Theorems.hex_4b.hex_a2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_setCn_of
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.setCn_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:58.480265+00:00
-- url     : https://prove2.me/theorems/4ba24afb-5cad-5142-81a5-1219193c5025
-- title:
--   Num: set Cn of
-- statement:
--   The Num construction uses the set Cn of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FourthHypothesisOfParams.lean#L36-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FourthHypothesisOfParams.lean#L36-L73

import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.setCn_of (B : WeightFamilies.Prov D) (hO : OPO L B) (hDom : DomAt D L D.R.m T.nWn 1000) :
    Inh.SetCn L B 10 1000 (runOf T S hZ).ka (runOf T S hZ).wL (runOf T S hZ).wF T.TO T.nP T.nWn (h0R T) := by sorry
