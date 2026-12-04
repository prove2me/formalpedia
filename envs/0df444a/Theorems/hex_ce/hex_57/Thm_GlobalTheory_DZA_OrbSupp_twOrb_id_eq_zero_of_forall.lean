-- Prove2me | Theorems.hex_ce.hex_57.Thm_GlobalTheory_DZA_OrbSupp_twOrb_id_eq_zero_of_forall
-- name    : GlobalTheory.DZA.OrbSupp.twOrb_id_eq_zero_of_forall
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:25:53.161066+00:00
-- url     : https://prove2.me/theorems/ce57aecf-d601-516b-9ec9-9ba44ab8e971
-- title:
--   Orb Supp: tw Orb id eq zero of forall
-- statement:
--   The Orb Supp construction uses the tw Orb id eq zero of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbIdEqZeroOfForall.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbIdEqZeroOfForall.lean#L29-L31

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

theorem GlobalTheory.DZA.OrbSupp.twOrb_id_eq_zero_of_forall (K : Subgroup G) (γ : G) (f : G → ℂ) (h : ∀ x, f (x⁻¹ * γ * x) = 0) :
    twOrb (MonoidHom.id G) K γ f = 0 := by sorry
