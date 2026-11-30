-- Prove2me | Theorems.hex_9b.hex_2a.Thm_LateralTheory_EtaleFoundations_TwFlat_phi_theta
-- name    : LateralTheory.EtaleFoundations.TwFlat.phi_theta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:10.692243+00:00
-- url     : https://prove2.me/theorems/9b2a3f0f-f437-51db-a2e2-bfab030b94fc
-- title:
--   Tw Flat: phi theta
-- statement:
--   The Tw Flat construction uses the phi theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistSectionsFlatOfQuotientIso.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistSectionsFlatOfQuotientIso.lean#L127-L135

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_fb.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSheafFlat
import Definitions.hex_cc.hex_ff.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsFlatOfQuotientIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
set_option linter.unusedSectionVars false
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwFlat
open GlobalTheory.EtC
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A]

theorem LateralTheory.EtaleFoundations.TwFlat.phi_theta [Nontrivial A] (i : ℤ) : phi i ∘ₗ theta (q := q) (A := A) i = LinearMap.id := by sorry
