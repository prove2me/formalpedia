-- Prove2me | Theorems.hex_5e.hex_9b.Thm_GlobalTheory_Orb_exists_nt_inv
-- name    : GlobalTheory.Orb.exists_nt_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:36:18.450784+00:00
-- url     : https://prove2.me/theorems/5e9b9c8a-94c9-5a2a-931f-dbe93aecf764
-- title:
--   Orb: exists nt inv
-- statement:
--   The Orb construction uses the exists nt inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientIntegralEqZeroOfNormalisedCosetIntegrals.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/QuotientIntegralEqZeroOfNormalisedCosetIntegrals.lean#L26-L29

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_a6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralEqZeroOfNormalisedCosetIntegrals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H]

theorem GlobalTheory.Orb.exists_nt_inv {T N : Subgroup H} (hnorm : ∀ t ∈ T, ∀ n ∈ N, t * n * t⁻¹ ∈ N) (q : N × T) :
    ∃ r : N × T, (r.1 : H) * r.2 = ((q.1 : H) * q.2)⁻¹ := by sorry
