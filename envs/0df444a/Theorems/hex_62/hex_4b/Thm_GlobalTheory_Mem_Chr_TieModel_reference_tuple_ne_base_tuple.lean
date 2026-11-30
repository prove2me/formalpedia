-- Prove2me | Theorems.hex_62.hex_4b.Thm_GlobalTheory_Mem_Chr_TieModel_reference_tuple_ne_base_tuple
-- name    : GlobalTheory.Mem.Chr.TieModel.reference_tuple_ne_base_tuple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:44.167483+00:00
-- url     : https://prove2.me/theorems/624b7143-6f58-5de9-b9f9-4f6701484348
-- title:
--   Tie Model: reference tuple ne base tuple
-- statement:
--   The Tie Model construction uses the reference tuple ne base tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ReferenceTupleNeBaseTuple.lean#L357-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ReferenceTupleNeBaseTuple.lean#L357-L362

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ReferenceTupleNeBaseTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.TieModel
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem GlobalTheory.Mem.Chr.TieModel.reference_tuple_ne_base_tuple (Tp : TupTied D C nch) : D.what₂.mu0 ≠ D.what₂.muStar := by sorry
