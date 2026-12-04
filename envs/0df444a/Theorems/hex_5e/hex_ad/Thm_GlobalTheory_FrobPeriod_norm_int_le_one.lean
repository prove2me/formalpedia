-- Prove2me | Theorems.hex_5e.hex_ad.Thm_GlobalTheory_FrobPeriod_norm_int_le_one
-- name    : GlobalTheory.FrobPeriod.norm_int_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:27.461576+00:00
-- url     : https://prove2.me/theorems/5eadde16-a84f-5c62-be2e-96fc250eb8bf
-- title:
--   Frob Period: norm int le one
-- statement:
--   The Frob Period construction uses the norm int le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodDatumFrobeniusRestrictHostField.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodDatumFrobeniusRestrictHostField.lean#L13-L20

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostFieldPadicEmbeddingMemMaxUnramifiedStatement
import Definitions.hex_cc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbeddingStatement
import Definitions.hex_2f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSignStatement
import Definitions.hex_b1.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDatumFrobeniusRestrictHostField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.FrobPeriod

theorem GlobalTheory.FrobPeriod.norm_int_le_one {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [NumberField E]
    (c : E →+* PadicAlgCl l) (x : 𝓞 E) : ‖c (x : E)‖ ≤ 1 := by sorry
