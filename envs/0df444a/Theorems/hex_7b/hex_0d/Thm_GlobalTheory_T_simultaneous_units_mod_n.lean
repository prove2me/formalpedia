-- Prove2me | Theorems.hex_7b.hex_0d.Thm_GlobalTheory_T_simultaneous_units_mod_n
-- name    : GlobalTheory.T.simultaneous_units_mod_n
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:35:45.167913+00:00
-- url     : https://prove2.me/theorems/7b0dba65-5424-40bd-bc03-289533129be6
-- title:
--   T: simultaneous units mod n
-- statement:
--   The T construction uses the simultaneous units mod n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimultaneousUnitsModNStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimultaneousUnitsModNStatement.lean#L7-L8

import Mathlib
import Definitions.hex_89.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModN
import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.simultaneous_units_mod_n : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ), 0 < N → ∀ T₁ T₂ : 𝓞 E →+ ℤ, (∀ c, T₁ (H.bar c) = - T₁ c) → (∀ c, T₂ (H.bar c) = - T₂ c) → (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₁ (c * d)) → ∃ b : 𝓞 E, c = N • b) → (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₂ (c * d)) → ∃ b : 𝓞 E, c = N • b) → ∃ μ ν : 𝓞 E, (∃ b : 𝓞 E, μ * ν - 1 = N • b) ∧ (∃ b : 𝓞 E, H.bar μ - μ = N • b) ∧ ∀ c : 𝓞 E, (N : ℤ) ∣ T₁ (μ * c) - T₂ c := by sorry
