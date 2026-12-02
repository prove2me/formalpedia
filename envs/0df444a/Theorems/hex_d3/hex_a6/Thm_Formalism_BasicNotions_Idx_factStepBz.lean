-- Prove2me | Theorems.hex_d3.hex_a6.Thm_Formalism_BasicNotions_Idx_factStepBz
-- name    : Formalism.BasicNotions.Idx.factStepBz
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:50.210835+00:00
-- url     : https://prove2.me/theorems/d3a617e2-40ac-5e10-a018-b821b473c9d5
-- title:
--   Idx: fact Step Bz
-- statement:
--   The Idx construction uses the fact Step Bz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L565-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L565-L616

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory SkeletonIndexLemmas

theorem Formalism.BasicNotions.Idx.factStepBz {D : D7} (X : DivX D) : FactStepBz X := by sorry
