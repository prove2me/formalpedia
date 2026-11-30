-- Prove2me | Theorems.hex_d7.hex_a6.Thm_GlobalTheory_K5_OnDVR_dvr_of_span_maximal
-- name    : GlobalTheory.K5.OnDVR.dvr_of_span_maximal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:49:24.163925+00:00
-- url     : https://prove2.me/theorems/d7a6145a-039d-45d2-8fe3-b7af455e2abc
-- title:
--   On DVR: dvr of span maximal
-- statement:
--   The On DVR construction uses the dvr of span maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L12-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L12-L69

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5

theorem GlobalTheory.K5.OnDVR.dvr_of_span_maximal {S : Type*} [CommRing S] [IsNoetherianRing S] (π : S)
    (hmax : (Ideal.span {π}).IsMaximal) (hall : ∀ M : Ideal S, M.IsMaximal → π ∈ M)
    (hnil : ¬ IsNilpotent π) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S ∧ Irreducible π := by sorry
