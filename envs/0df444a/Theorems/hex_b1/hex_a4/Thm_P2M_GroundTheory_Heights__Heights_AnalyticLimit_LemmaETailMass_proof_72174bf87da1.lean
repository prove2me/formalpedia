-- Prove2me | Theorems.hex_b1.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:00.3845+00:00
-- url     : https://prove2.me/theorems/b1a4f42b-87bd-4c79-b42a-13ae5099ead7
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETail Mass proof 72174bf87da1: P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETail Mass proof 72174bf87da1
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETail Mass proof 72174bf87da1 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Lemma ETail Mass proof 72174bf87da1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailMass.lean#L13-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailMass.lean#L13-L54

import Mathlib
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
import Definitions.hex_bb.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncMass
import Definitions.hex_57.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
import Definitions.hex_ac.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailMass
import Theorems.hex_dd.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_proof_a673b9071a38
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_fc.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailLog_proof_94fe24983c2c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1 (hT : LemmaETrunc.Statement) (hC : LemmaETruncMass.Statement)
    (hB : LemmaETruncTail.Statement) : LemmaETailMass.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«LemmaETailMass».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1
