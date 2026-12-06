-- Prove2me | Theorems.hex_6d.hex_1a.Thm_GlobalTheory_FundSeq_ontoAt
-- name    : GlobalTheory.FundSeq.ontoAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:55:44.908473+00:00
-- url     : https://prove2.me/theorems/6d1afc41-a698-5580-8138-5f7bf0bf9880
-- title:
--   Fund Seq: onto At
-- statement:
--   The Fund Seq construction uses the onto At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SurjectiveHalf.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SurjectiveHalf.lean#L11-L13

import Mathlib
import Definitions.hex_15.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsCrisPOfIsCrisDR
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsDataStatement
import Definitions.hex_c7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjectiveStatement
import Definitions.hex_2a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjectiveStatement
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open GlobalTheory GlobalTheory.FundSeq

theorem GlobalTheory.FundSeq.ontoAt (l : ℕ) [Fact l.Prime] : OntoAt l := by sorry
