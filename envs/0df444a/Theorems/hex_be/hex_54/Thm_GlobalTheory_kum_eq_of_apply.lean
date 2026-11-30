-- Prove2me | Theorems.hex_be.hex_54.Thm_GlobalTheory_kum_eq_of_apply
-- name    : GlobalTheory.kum_eq_of_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:32:45.290304+00:00
-- url     : https://prove2.me/theorems/be54c930-0154-4342-9cec-931e16c3a230
-- title:
--   Global Theory: kum eq of apply
-- statement:
--   The Global Theory construction uses the kum eq of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCochainCharacterGaloisInvariantClass.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCochainCharacterGaloisInvariantClass.lean#L10-L20

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_d6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacterStatement
import Definitions.hex_48.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CochainCoboundaryProdHomIdentitiesStatement
import Definitions.hex_c6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorOfCharStatement
import Definitions.hex_84.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainCharacterGaloisInvariantClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.kum_eq_of_apply {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {N : ℕ} (hN : 0 < N) {ζ θ : Ω}
    (hζ : IsPrimitiveRoot ζ N) (hθ : θ ≠ 0) (g : Ω ≃ₐ[K] Ω) (i : ZMod N) (hg : g θ = ζ ^ i.val * θ) :
    kum ζ θ g = i := by sorry
