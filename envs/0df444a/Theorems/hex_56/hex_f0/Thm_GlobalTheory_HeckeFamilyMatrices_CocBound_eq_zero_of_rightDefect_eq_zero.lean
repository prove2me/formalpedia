-- Prove2me | Theorems.hex_56.hex_f0.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_eq_zero_of_rightDefect_eq_zero
-- name    : GlobalTheory.HeckeFamilyMatrices.CocBound.eq_zero_of_rightDefect_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:13.430489+00:00
-- url     : https://prove2.me/theorems/56f0c36c-8050-5b34-a0ac-118f0cfc25ff
-- title:
--   Coc Bound: eq zero of right Defect eq zero
-- statement:
--   The Coc Bound construction uses the eq zero of right Defect eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankCocycleExtensionLeOrderThreeRelationAdd.lean#L58-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankCocycleExtensionLeOrderThreeRelationAdd.lean#L58-L100

import Mathlib
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_7d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound
variable {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.HeckeFamilyMatrices.CocBound.eq_zero_of_rightDefect_eq_zero (Γ : Subgroup G) (ρ : G → E →ₗ[ℂ] E) (s t : G)
    (hρ : ∀ g h v, ρ (g * h) v = ρ h (ρ g v)) (h1 : ∀ v, ρ 1 v = v)
    (hgen : Subgroup.closure ({s, t} : Set G) = ⊤) (u : G → E)
    (hu : u ∈ extn Γ ρ s) (hΦ : rightDefect ρ t u = 0) (hu1 : u 1 = 0) : u = 0 := by sorry
