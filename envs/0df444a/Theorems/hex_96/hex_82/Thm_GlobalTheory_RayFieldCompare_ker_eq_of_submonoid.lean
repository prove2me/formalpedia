-- Prove2me | Theorems.hex_96.hex_82.Thm_GlobalTheory_RayFieldCompare_ker_eq_of_submonoid
-- name    : GlobalTheory.RayFieldCompare.ker_eq_of_submonoid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:44.573275+00:00
-- url     : https://prove2.me/theorems/9682e7bf-b83b-5962-a598-45bdf699571c
-- title:
--   Ray Field Compare: ker eq of submonoid
-- statement:
--   The Ray Field Compare construction uses the ker eq of submonoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L12-L48

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise

theorem GlobalTheory.RayFieldCompare.ker_eq_of_submonoid {H G : Type*} [CommGroup H] [Group G] [Finite G] (M : Submonoid H)
    (hM : Subgroup.closure (M : Set H) = ⊤) (P : Subgroup H) (φ : H →* G)
    (h : ∀ m ∈ M, φ m = 1 ↔ m ∈ P) : φ.ker = P := by sorry
