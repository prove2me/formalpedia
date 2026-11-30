-- Prove2me | Theorems.hex_73.hex_b2.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre_b63f11a8f76e
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre_b63f11a8f76e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:04:14.647088+00:00
-- url     : https://prove2.me/theorems/73b2a10d-f68c-59eb-a0e0-f68b32de7aa5
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr dp of pre b63f11a8f76e: P2 M Fubini Study Chow Height Formula  Adr dp of pre b63f11a8f76e
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr dp of pre b63f11a8f76e construction uses the P2 M Fubini Study Chow Height Formula  Adr dp of pre b63f11a8f76e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpOfPre.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpOfPre.lean#L12-L12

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre_b63f11a8f76e : ∀ (B : Type) [CommRing B] (J : Ideal B) (γ : ℕ → B → B) (s : Set B), IsPreDP J γ → J = Ideal.span s → (∀ x ∈ s, ∀ m n : ℕ, n ≠ 0 → γ m (γ n x) = (m.uniformBell n : B) * γ (m * n) x) → ∃ δ : DividedPowers J, δ.dpow = γ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«dp_of_pre» := P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre_b63f11a8f76e
