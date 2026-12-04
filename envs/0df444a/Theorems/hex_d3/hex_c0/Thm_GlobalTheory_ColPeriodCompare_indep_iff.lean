-- Prove2me | Theorems.hex_d3.hex_c0.Thm_GlobalTheory_ColPeriodCompare_indep_iff
-- name    : GlobalTheory.ColPeriodCompare.indep_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:05:37.321012+00:00
-- url     : https://prove2.me/theorems/d3c0fad7-c1a2-50d1-84ad-7e52b609cfaa
-- title:
--   Col Period Compare: indep iff
-- statement:
--   The Col Period Compare construction uses the indep iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainWideTwistTransport.lean#L135-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainWideTwistTransport.lean#L135-L150

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainCompatibleTwistTransport
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriodCompare
open NumberField IsDedekindDomain

theorem GlobalTheory.ColPeriodCompare.indep_iff {K C M N : Type} [Field K] [Field C] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module C N] (j : M → N) :
    (∀ s : Finset M, LinearIndependent K (fun x : s => (x : M)) → LinearIndependent C (fun x : s => j x)) ↔
      ∀ (n : ℕ) (v : Fin n → M), LinearIndependent K v → LinearIndependent C (fun a => j (v a)) := by sorry
