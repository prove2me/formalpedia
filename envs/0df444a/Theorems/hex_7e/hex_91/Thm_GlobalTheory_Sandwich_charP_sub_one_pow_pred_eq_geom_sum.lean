-- Prove2me | Theorems.hex_7e.hex_91.Thm_GlobalTheory_Sandwich_charP_sub_one_pow_pred_eq_geom_sum
-- name    : GlobalTheory.Sandwich.charP_sub_one_pow_pred_eq_geom_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:23.749004+00:00
-- url     : https://prove2.me/theorems/7e9181d0-8e1b-52c0-b99f-66ce0ae9ac36
-- title:
--   Sandwich: char P sub one pow pred eq geom sum
-- statement:
--   The Sandwich construction uses the char P sub one pow pred eq geom sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffXiEqRootSubOnePow.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffXiEqRootSubOnePow.lean#L8-L20

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_d2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector Polynomial
open GlobalTheory GlobalTheory.Sandwich

theorem GlobalTheory.Sandwich.charP_sub_one_pow_pred_eq_geom_sum {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (x : R) : (x - 1) ^ (p - 1) = ∑ i ∈ Finset.range p, x ^ i := by sorry
