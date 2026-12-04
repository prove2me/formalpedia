-- Prove2me | Theorems.hex_a4.hex_7e.Thm_GlobalTheory_DZA_OrbSupp_exists_conj_ne_zero
-- name    : GlobalTheory.DZA.OrbSupp.exists_conj_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:26:06.448265+00:00
-- url     : https://prove2.me/theorems/a47ec634-3ec5-5023-8aa2-bf2dee215c10
-- title:
--   Orb Supp: exists conj ne zero
-- statement:
--   The Orb Supp construction uses the exists conj ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbIdEqZeroOfForall.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbIdEqZeroOfForall.lean#L25-L27

import Mathlib
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbIdEqZeroOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DZA GlobalTheory.DZA.OrbSupp
open GlobalTheory.BCT
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.DZA.OrbSupp.exists_conj_ne_zero (K : Subgroup G) (γ : G) (f : G → ℂ) (h : twOrb (MonoidHom.id G) K γ f ≠ 0) :
    ∃ x, f (x⁻¹ * γ * x) ≠ 0 := by sorry
