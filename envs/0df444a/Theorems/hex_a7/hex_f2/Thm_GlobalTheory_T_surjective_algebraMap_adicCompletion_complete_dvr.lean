-- Prove2me | Theorems.hex_a7.hex_f2.Thm_GlobalTheory_T_surjective_algebraMap_adicCompletion_complete_dvr
-- name    : GlobalTheory.T.surjective_algebraMap_adicCompletion_complete_dvr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:38:00.446883+00:00
-- url     : https://prove2.me/theorems/a7f264bc-1479-43f2-92b5-97dd2cf1ecb1
-- title:
--   T: surjective algebra Map adic Completion complete dvr
-- statement:
--   The T construction uses the surjective algebra Map adic Completion complete dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SurjectiveAlgebraMapAdicCompletionCompleteDvrStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SurjectiveAlgebraMapAdicCompletionCompleteDvrStatement.lean#L8-L9

import Mathlib
import Definitions.hex_dc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SurjectiveAlgebraMapAdicCompletionCompleteDvr
import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SurjectiveAlgebraMapAdicCompletionCompleteDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.surjective_algebraMap_adicCompletion_complete_dvr : ∀ {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (π : W) (hπ : Irreducible π) (hc : IsAdicComplete (Ideal.span {π}) W) (v : HeightOneSpectrum W), Function.Surjective (algebraMap Qq (v.adicCompletion Qq)) := by sorry
