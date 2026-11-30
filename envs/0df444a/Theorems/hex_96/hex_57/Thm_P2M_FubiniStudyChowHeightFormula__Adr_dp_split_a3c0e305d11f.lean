-- Prove2me | Theorems.hex_96.hex_57.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_split_a3c0e305d11f
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_dp_split_a3c0e305d11f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:10.932367+00:00
-- url     : https://prove2.me/theorems/9657c45f-1313-579b-a088-c9362e64ecc3
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr dp split a3c0e305d11f: P2 M Fubini Study Chow Height Formula  Adr dp split a3c0e305d11f
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr dp split a3c0e305d11f construction uses the P2 M Fubini Study Chow Height Formula  Adr dp split a3c0e305d11f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpOfPre.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpOfPre.lean#L14-L14

import Mathlib
import Definitions.hex_b3.hex_e6.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpSplit
import Definitions.hex_04.hex_07.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpOfPre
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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr

theorem P2M_FubiniStudyChowHeightFormula__Adr_dp_split_a3c0e305d11f : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (P : Type) [CommRing P] [Algebra B P] (ε : P →ₐ[B] B) (𝔞 : Ideal P) (η : DividedPowers 𝔞), (∀ p, p ∈ 𝔞 ↔ ε p = 0) → ∃ θ : DividedPowers (J.map (algebraMap B P) ⊔ 𝔞), IsDPMorphism δ θ (algebraMap B P) ∧ ∀ n, ∀ p ∈ 𝔞, θ.dpow n p = η.dpow n p := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«dp_split» := P2M_FubiniStudyChowHeightFormula__Adr_dp_split_a3c0e305d11f
