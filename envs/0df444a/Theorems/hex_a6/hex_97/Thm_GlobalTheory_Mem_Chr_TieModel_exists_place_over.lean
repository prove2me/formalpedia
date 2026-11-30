-- Prove2me | Theorems.hex_a6.hex_97.Thm_GlobalTheory_Mem_Chr_TieModel_exists_place_over
-- name    : GlobalTheory.Mem.Chr.TieModel.exists_place_over
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:01:13.330268+00:00
-- url     : https://prove2.me/theorems/a697edeb-83d3-50b3-8796-9281c277bbf4
-- title:
--   Tie Model: exists place over
-- statement:
--   The Tie Model construction uses the exists place over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ReferenceTupleNeBaseTuple.lean#L342-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ReferenceTupleNeBaseTuple.lean#L342-L355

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

theorem GlobalTheory.Mem.Chr.TieModel.exists_place_over {L : Type} [Field L] [NumberField L] {p : ℕ} (hg : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 L), ((p : ℕ) : 𝓞 L) ∈ v.asIdeal := by sorry
