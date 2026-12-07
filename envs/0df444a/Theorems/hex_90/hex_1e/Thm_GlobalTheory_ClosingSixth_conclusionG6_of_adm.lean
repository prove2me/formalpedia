-- Prove2me | Theorems.hex_90.hex_1e.Thm_GlobalTheory_ClosingSixth_conclusionG6_of_adm
-- name    : GlobalTheory.ClosingSixth.conclusionG6_of_adm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:17:01.705486+00:00
-- url     : https://prove2.me/theorems/901e7cc3-b6b6-5683-8c36-315f6af80226
-- title:
--   Closing Sixth: conclusion G6 of adm
-- statement:
--   The Closing Sixth construction uses the conclusion G6 of adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAdmissible.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAdmissible.lean#L18-L21

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecompositionStatement
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthWeightStatementStatement
import Definitions.hex_54.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthCharacterEqualityStatement
import Definitions.hex_91.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterStatement
import Definitions.hex_3a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProductStatement
import Definitions.hex_98.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpolyStatement
import Definitions.hex_58.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigencharacterOfSummandCharZeroStatement
import Definitions.hex_09.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModelStatement
import Definitions.hex_9e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StringRankOneLengthAndMultisetSumSingletonStatement
import Definitions.hex_ec.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCountOfSsRankStatement
import Definitions.hex_3b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG6OfAllPartsStatement
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG6OfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
open GlobalTheory GlobalTheory.ClosingSixth

theorem GlobalTheory.ClosingSixth.conclusionG6_of_adm : ∀ D : D7, SumRepresentations.admitted D → RbEx D → SumRepresentations.ConclusionG6 D := by sorry
