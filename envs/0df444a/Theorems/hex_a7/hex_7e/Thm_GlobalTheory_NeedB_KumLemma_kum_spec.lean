-- Prove2me | Theorems.hex_a7.hex_7e.Thm_GlobalTheory_NeedB_KumLemma_kum_spec
-- name    : GlobalTheory.NeedB.KumLemma.kum_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:33:51.716688+00:00
-- url     : https://prove2.me/theorems/a77edcba-18fd-4ce9-93d4-aec18cb73993
-- title:
--   Kum Lemma: kum spec
-- statement:
--   The Kum Lemma construction uses the kum spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExponentOfGaloisElementIsKummerCharacter.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerExponentOfGaloisElementIsKummerCharacter.lean#L34-L40

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.KumLemma
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.NeedB.KumLemma.kum_spec {N : ℕ} [NeZero N] {ζ θ : Ω} (hζ : IsPrimitiveRoot ζ N) (hθ : θ ≠ 0)
    (hN : θ ^ N ∈ Set.range (algebraMap K Ω)) (g : Ω ≃ₐ[K] Ω) :
    g θ = ζ ^ (kum (N := N) ζ θ g).val * θ := by sorry
