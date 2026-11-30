-- Prove2me | Theorems.hex_cc.hex_4d.Thm_GlobalTheory_T_orbit_sum_local_parts
-- name    : GlobalTheory.T.orbit_sum_local_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:40.24334+00:00
-- url     : https://prove2.me/theorems/cc4d91fd-48e0-5251-8668-f2fe1d31e5a9
-- title:
--   T: orbit sum local parts
-- statement:
--   The T construction uses the orbit sum local parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumLocalParts.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumLocalParts.lean#L6-L11

import Mathlib
import Definitions.hex_66.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantsMonomialApproximation
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
import Definitions.hex_5c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumLocalParts
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.orbit_sum_local_parts : ∀ (G : Type) [Group G] (H K : Subgroup G) (F : G ⧸ K → ℂ), (∀ h : H, ∀ x : G ⧸ K, F (h • x) = F x) →
    ∑ᶠ q : DoubleCoset.Quotient (H : Set G) (K : Set G),
        (1 / (Nat.card (GlobalTheory.LKLoc.locPart H K (Quotient.out q)) : ℂ)) * F (QuotientGroup.mk (Quotient.out q)) =
      ∑ᶠ a : MulAction.orbitRel.Quotient H (G ⧸ K),
        (1 / (Nat.card (MulAction.stabilizer H (Quotient.out a)) : ℂ)) * F (Quotient.out a) := by sorry
