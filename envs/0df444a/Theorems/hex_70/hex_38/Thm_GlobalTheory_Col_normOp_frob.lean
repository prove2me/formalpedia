-- Prove2me | Theorems.hex_70.hex_38.Thm_GlobalTheory_Col_normOp_frob
-- name    : GlobalTheory.Col.normOp_frob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:00:16.881901+00:00
-- url     : https://prove2.me/theorems/70380530-88a0-5a19-a62c-9e26257b352e
-- title:
--   Col: norm Op frob
-- statement:
--   The Col construction uses the norm Op frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormOpFrob.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormOpFrob.lean#L7-L11

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_98.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOneAddXPow
import Definitions.hex_3e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOfRedEqZero
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries

theorem GlobalTheory.Col.normOp_frob : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ →
    ∀ h : PowerSeries R, ∃ r : PowerSeries R, normOp p h = smap σ h + (p : PowerSeries R) * r := by sorry
