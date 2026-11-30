-- Prove2me | Theorems.hex_7a.hex_8b.Thm_GlobalTheory_OrbFinAf_mul_mem_IntV_eventually
-- name    : GlobalTheory.OrbFinAf.mul_mem_IntV_eventually
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:00.310225+00:00
-- url     : https://prove2.me/theorems/7a8b0bb0-f51f-55a6-9b3e-ae4a4cdf4a43
-- title:
--   Orb Fin Af: mul mem Int V eventually
-- statement:
--   The Orb Fin Af construction uses the mul mem Int V eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralUnitaryPointsAtPlaceMulMem.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralUnitaryPointsAtPlaceMulMem.lean#L41-L64

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_f8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryPointsAtPlaceMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.OrbFinAf

theorem GlobalTheory.OrbFinAf.mul_mem_IntV_eventually : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p),
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ a ∈ IntV G v, ∀ b ∈ IntV G v, a * b ∈ IntV G v := by sorry
