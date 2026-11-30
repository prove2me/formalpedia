-- Prove2me | Theorems.hex_c5.hex_a4.Thm_GlobalTheory_PD_KSpan_alt_mem_of_span
-- name    : GlobalTheory.PD.KSpan.alt_mem_of_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:11.761494+00:00
-- url     : https://prove2.me/theorems/c5a4e066-828b-53e9-860b-6f0476a93ac0
-- title:
--   KSpan: alt mem of span
-- statement:
--   The KSpan construction uses the alt mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraComapSpanEqTop.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraComapSpanEqTop.lean#L12-L40

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_77.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraComapSpanEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.KSpan

theorem GlobalTheory.PD.KSpan.alt_mem_of_span {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {n : ℕ} (f : M [⋀^Fin n]→ₗ[K] N) (s : Set M) (hs : Submodule.span K s = ⊤) (T : Submodule K N)
    (hT : ∀ v : Fin n → M, (∀ i, v i ∈ s) → f v ∈ T) (v : Fin n → M) : f v ∈ T := by sorry
